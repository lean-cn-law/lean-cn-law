import CnLaw.Kernel.LegalModel.Attributes

/-!
# 广告法：广告内容准则与代言同意

《中华人民共和国广告法》（`cn_05_022`，2021-04-29 施行）第8条、第9条、第10条、第11条、
第12条、第13条、第14条、第17条、第19条、第20条、第21条、第23条、第24条、第25条、
第26条、第27条、第33条的语义模型。
每个模型只覆盖条文的一个义务、禁止结构，三态取值采用强 Kleene 逻辑，具体边界由定理逐格锁定。
-/

namespace CnLaw.Semantics.Economic.Advertising.ContentStandards

open CnLaw CnLaw.Organization

/-- 第8条第1款：广告中对商品或者服务有表示的应当准确、清楚、明白的义务与违反。 -/
@[legal_model] structure Art8RepresentationOutcome where
  /-- 对商品或者服务作出表示时准确、清楚、明白表示的义务成立。 -/
  dutyApplies : FactStatus
  /-- 广告中对商品或者服务有表示而未准确、清楚、明白表示。 -/
  violated : FactStatus

@[legal_model] def art8Representation :
    LegalModel (FactStatus → FactStatus → Art8RepresentationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 8, "1"⟩,
       "广告中对商品的性能、功能、产地、用途、质量、成分、价格、生产者、有效期限、允诺等或者对服务的内容、提供者、形式、质量、价格、允诺等有表示的，应当准确、清楚、明白。"⟩
     methods := [.literal]
     conclusion := "广告中对商品的性能、功能、产地、用途、质量、成分、价格、生产者、有效期限、允诺等或者对服务的内容、提供者、形式、质量、价格、允诺等有表示（`makesRepresentationAboutGoodsOrServices`）时，准确、清楚、明白表示的义务（`dutyApplies`）成立；义务成立而未准确、清楚、明白表示（`representationAccurateClearUnderstandable` 明确否定）时违反（`violated`）成立；义务成立而是否准确、清楚、明白未定时未定。"
     scopeNote := "只核第8条第1款对商品或者服务有表示时准确、清楚、明白表示的义务。广告对商品或者服务是否有表示、表示是否准确、清楚、明白作为外部事实提供；第8条第2款附带赠送商品或者服务的明示要求、第8条第3款法律、行政法规规定应当明示内容的显著、清晰表示不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "广告中对商品的性能、功能、产地、用途、质量、成分、价格、生产者、有效期限、允诺等或者对服务的内容、提供者、形式、质量、价格、允诺等有表示",
       "该表示准确、清楚、明白"
     ] },
   fun makesRepresentationAboutGoodsOrServices representationAccurateClearUnderstandable =>
     { dutyApplies := makesRepresentationAboutGoodsOrServices
       violated := makesRepresentationAboutGoodsOrServices.and representationAccurateClearUnderstandable.not }⟩

theorem art8_duty_iff (makesRepresentationAboutGoodsOrServices representationAccurateClearUnderstandable : FactStatus) :
    (art8Representation.expected makesRepresentationAboutGoodsOrServices representationAccurateClearUnderstandable).dutyApplies = .established ↔
      makesRepresentationAboutGoodsOrServices = .established := by
  cases makesRepresentationAboutGoodsOrServices <;> cases representationAccurateClearUnderstandable <;> decide

theorem art8_duty_negated_iff (makesRepresentationAboutGoodsOrServices representationAccurateClearUnderstandable : FactStatus) :
    (art8Representation.expected makesRepresentationAboutGoodsOrServices representationAccurateClearUnderstandable).dutyApplies = .negated ↔
      makesRepresentationAboutGoodsOrServices = .negated := by
  cases makesRepresentationAboutGoodsOrServices <;> cases representationAccurateClearUnderstandable <;> decide

theorem art8_duty_undetermined_iff (makesRepresentationAboutGoodsOrServices representationAccurateClearUnderstandable : FactStatus) :
    (art8Representation.expected makesRepresentationAboutGoodsOrServices representationAccurateClearUnderstandable).dutyApplies = .undetermined ↔
      makesRepresentationAboutGoodsOrServices = .undetermined := by
  cases makesRepresentationAboutGoodsOrServices <;> cases representationAccurateClearUnderstandable <;> decide

theorem art8_violation_iff (makesRepresentationAboutGoodsOrServices representationAccurateClearUnderstandable : FactStatus) :
    (art8Representation.expected makesRepresentationAboutGoodsOrServices representationAccurateClearUnderstandable).violated = .established ↔
      makesRepresentationAboutGoodsOrServices = .established ∧ representationAccurateClearUnderstandable = .negated := by
  cases makesRepresentationAboutGoodsOrServices <;> cases representationAccurateClearUnderstandable <;> decide

theorem art8_violation_negated_iff (makesRepresentationAboutGoodsOrServices representationAccurateClearUnderstandable : FactStatus) :
    (art8Representation.expected makesRepresentationAboutGoodsOrServices representationAccurateClearUnderstandable).violated = .negated ↔
      makesRepresentationAboutGoodsOrServices = .negated ∨ representationAccurateClearUnderstandable = .established := by
  cases makesRepresentationAboutGoodsOrServices <;> cases representationAccurateClearUnderstandable <;> decide

theorem art8_violation_undetermined_iff (makesRepresentationAboutGoodsOrServices representationAccurateClearUnderstandable : FactStatus) :
    (art8Representation.expected makesRepresentationAboutGoodsOrServices representationAccurateClearUnderstandable).violated = .undetermined ↔
      makesRepresentationAboutGoodsOrServices ≠ .negated ∧ representationAccurateClearUnderstandable ≠ .established ∧
        (makesRepresentationAboutGoodsOrServices = .undetermined ∨ representationAccurateClearUnderstandable = .undetermined) := by
  cases makesRepresentationAboutGoodsOrServices <;> cases representationAccurateClearUnderstandable <;> decide

theorem art8_boundaries :
    (art8Representation.expected .established .negated).violated = .established ∧
    (art8Representation.expected .established .established).violated = .negated ∧
    (art8Representation.expected .negated .negated).violated = .negated ∧
    (art8Representation.expected .established .negated).dutyApplies = .established := by
  decide

theorem art8_unknown_boundaries :
    (art8Representation.expected .established .undetermined).violated = .undetermined ∧
    (art8Representation.expected .undetermined .negated).violated = .undetermined ∧
    (art8Representation.expected .undetermined .established).violated = .negated ∧
    (art8Representation.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第9条：广告不得含有使用国旗国歌国徽、国家机关名义、国家级等用语、淫秽色情等所列禁止情形。 -/
@[legal_model] def art9ProhibitedContent :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 9, "1"⟩,
       "广告不得有下列情形：（一）使用或者变相使用中华人民共和国的国旗、国歌、国徽，军旗、军歌、军徽；（二）使用或者变相使用国家机关、国家机关工作人员的名义或者形象；（三）使用“国家级”、“最高级”、“最佳”等用语；（四）损害国家的尊严或者利益，泄露国家秘密；（五）妨碍社会安定，损害社会公共利益；（六）危害人身、财产安全，泄露个人隐私；（七）妨碍社会公共秩序或者违背社会良好风尚；（八）含有淫秽、色情、赌博、迷信、恐怖、暴力的内容；（九）含有民族、种族、宗教、性别歧视的内容；（十）妨碍环境、自然资源或者文化遗产保护；（十一）法律、行政法规规定禁止的其他情形。"⟩
     methods := [.literal]
     conclusion := "广告（`advertisement`）含有第9条所列禁止情形之一（`containsArticle9ProhibitedCircumstance`）均确认时，违反第9条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第9条广告不得含有所列情形的禁止。广告是否使用或者变相使用国旗、国歌、国徽、军旗、军歌、军徽，使用或者变相使用国家机关、国家机关工作人员的名义或者形象，使用“国家级”“最高级”“最佳”等用语，损害国家尊严或者利益、泄露国家秘密，妨碍社会安定、损害社会公共利益，危害人身财产安全、泄露个人隐私，妨碍社会公共秩序或者违背社会良好风尚，含有淫秽、色情、赌博、迷信、恐怖、暴力内容，含有民族、种族、宗教、性别歧视内容，妨碍环境、自然资源或者文化遗产保护，或者属于法律、行政法规规定禁止的其他情形，作为外部事实提供；法律责任条款不在本模型展开。"
     externalFacts := [
       "广告含有第9条所列任一禁止情形，即使用或者变相使用国旗国歌国徽军旗军歌军徽、使用或者变相使用国家机关或者其工作人员名义或者形象、使用国家级最高级最佳等用语、损害国家尊严或者利益或者泄露国家秘密、妨碍社会安定或者损害社会公共利益、危害人身财产安全或者泄露个人隐私、妨碍社会公共秩序或者违背社会良好风尚、含有淫秽色情赌博迷信恐怖暴力内容、含有民族种族宗教性别歧视内容、妨碍环境自然资源或者文化遗产保护、法律行政法规规定禁止的其他情形"
     ] },
   fun advertisement containsArticle9ProhibitedCircumstance =>
     advertisement.and containsArticle9ProhibitedCircumstance⟩

theorem art9_iff (advertisement containsArticle9ProhibitedCircumstance : FactStatus) :
    art9ProhibitedContent.expected advertisement containsArticle9ProhibitedCircumstance = .established ↔
      advertisement = .established ∧ containsArticle9ProhibitedCircumstance = .established := by
  cases advertisement <;> cases containsArticle9ProhibitedCircumstance <;> decide

theorem art9_negated_iff (advertisement containsArticle9ProhibitedCircumstance : FactStatus) :
    art9ProhibitedContent.expected advertisement containsArticle9ProhibitedCircumstance = .negated ↔
      advertisement = .negated ∨ containsArticle9ProhibitedCircumstance = .negated := by
  cases advertisement <;> cases containsArticle9ProhibitedCircumstance <;> decide

theorem art9_undetermined_iff (advertisement containsArticle9ProhibitedCircumstance : FactStatus) :
    art9ProhibitedContent.expected advertisement containsArticle9ProhibitedCircumstance = .undetermined ↔
      advertisement ≠ .negated ∧ containsArticle9ProhibitedCircumstance ≠ .negated ∧
        (advertisement = .undetermined ∨ containsArticle9ProhibitedCircumstance = .undetermined) := by
  cases advertisement <;> cases containsArticle9ProhibitedCircumstance <;> decide

theorem art9_boundaries :
    art9ProhibitedContent.expected .established .established = .established ∧
    art9ProhibitedContent.expected .established .negated = .negated ∧
    art9ProhibitedContent.expected .negated .established = .negated ∧
    art9ProhibitedContent.expected .negated .negated = .negated := by
  decide

theorem art9_unknown_boundaries :
    art9ProhibitedContent.expected .established .undetermined = .undetermined ∧
    art9ProhibitedContent.expected .undetermined .established = .undetermined ∧
    art9ProhibitedContent.expected .negated .undetermined = .negated ∧
    art9ProhibitedContent.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第10条：广告不得损害未成年人和残疾人的身心健康。 -/
@[legal_model] def art10MinorDisabledHarm :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 10, "1"⟩,
       "广告不得损害未成年人和残疾人的身心健康。"⟩
     methods := [.literal]
     conclusion := "广告（`advertisement`）损害未成年人和残疾人的身心健康（`harmsMinorOrDisabledPhysicalMentalHealth`）均确认时，违反第10条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第10条广告不得损害未成年人和残疾人身心健康的禁止。广告是否损害未成年人或者残疾人的身心健康作为外部事实提供；针对未成年人的广告准则与法律责任条款不在本模型展开。"
     externalFacts := [
       "广告损害未成年人和残疾人的身心健康"
     ] },
   fun advertisement harmsMinorOrDisabledPhysicalMentalHealth =>
     advertisement.and harmsMinorOrDisabledPhysicalMentalHealth⟩

theorem art10_iff (advertisement harmsMinorOrDisabledPhysicalMentalHealth : FactStatus) :
    art10MinorDisabledHarm.expected advertisement harmsMinorOrDisabledPhysicalMentalHealth = .established ↔
      advertisement = .established ∧ harmsMinorOrDisabledPhysicalMentalHealth = .established := by
  cases advertisement <;> cases harmsMinorOrDisabledPhysicalMentalHealth <;> decide

theorem art10_negated_iff (advertisement harmsMinorOrDisabledPhysicalMentalHealth : FactStatus) :
    art10MinorDisabledHarm.expected advertisement harmsMinorOrDisabledPhysicalMentalHealth = .negated ↔
      advertisement = .negated ∨ harmsMinorOrDisabledPhysicalMentalHealth = .negated := by
  cases advertisement <;> cases harmsMinorOrDisabledPhysicalMentalHealth <;> decide

theorem art10_undetermined_iff (advertisement harmsMinorOrDisabledPhysicalMentalHealth : FactStatus) :
    art10MinorDisabledHarm.expected advertisement harmsMinorOrDisabledPhysicalMentalHealth = .undetermined ↔
      advertisement ≠ .negated ∧ harmsMinorOrDisabledPhysicalMentalHealth ≠ .negated ∧
        (advertisement = .undetermined ∨ harmsMinorOrDisabledPhysicalMentalHealth = .undetermined) := by
  cases advertisement <;> cases harmsMinorOrDisabledPhysicalMentalHealth <;> decide

theorem art10_boundaries :
    art10MinorDisabledHarm.expected .established .established = .established ∧
    art10MinorDisabledHarm.expected .established .negated = .negated ∧
    art10MinorDisabledHarm.expected .negated .established = .negated ∧
    art10MinorDisabledHarm.expected .negated .negated = .negated := by
  decide

theorem art10_unknown_boundaries :
    art10MinorDisabledHarm.expected .established .undetermined = .undetermined ∧
    art10MinorDisabledHarm.expected .undetermined .established = .undetermined ∧
    art10MinorDisabledHarm.expected .negated .undetermined = .negated ∧
    art10MinorDisabledHarm.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第11条第2款：广告使用引证内容应当真实、准确并表明出处的义务与违反。 -/
@[legal_model] structure Art11CitationOutcome where
  /-- 广告使用引证内容时真实、准确并表明出处的义务成立。 -/
  dutyApplies : FactStatus
  /-- 广告使用引证内容而未真实、准确并表明出处。 -/
  violated : FactStatus

@[legal_model] def art11Citation :
    LegalModel (FactStatus → FactStatus → Art11CitationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 11, "2"⟩,
       "广告使用数据、统计资料、调查结果、文摘、引用语等引证内容的，应当真实、准确，并表明出处。引证内容有适用范围和有效期限的，应当明确表示。"⟩
     methods := [.literal]
     conclusion := "广告使用数据、统计资料、调查结果、文摘、引用语等引证内容（`usesDataStatisticsSurveyResultsAbstractsQuotations`）时，引证内容真实、准确并表明出处，且引证内容有适用范围和有效期限时明确表示的义务（`dutyApplies`）成立；义务成立而未真实、准确并表明出处或者未明确表示适用范围和有效期限（`citationTrueAccurateAndSourceStated` 明确否定）时违反（`violated`）成立；义务成立而是否真实、准确并表明出处未定时未定。"
     scopeNote := "只核第11条第2款广告使用引证内容时真实、准确并表明出处以及明确表示适用范围和有效期限的义务。是否使用数据、统计资料、调查结果、文摘、引用语等引证内容以及引证内容是否真实、准确、表明出处、明确表示适用范围和有效期限作为外部事实提供；第11条第1款广告内容涉及行政许可事项的与许可内容相符合义务不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "广告使用数据、统计资料、调查结果、文摘、引用语等引证内容",
       "引证内容真实、准确并表明出处，有适用范围和有效期限的已明确表示"
     ] },
   fun usesDataStatisticsSurveyResultsAbstractsQuotations citationTrueAccurateAndSourceStated =>
     { dutyApplies := usesDataStatisticsSurveyResultsAbstractsQuotations
       violated := usesDataStatisticsSurveyResultsAbstractsQuotations.and citationTrueAccurateAndSourceStated.not }⟩

theorem art11_duty_iff (usesDataStatisticsSurveyResultsAbstractsQuotations citationTrueAccurateAndSourceStated : FactStatus) :
    (art11Citation.expected usesDataStatisticsSurveyResultsAbstractsQuotations citationTrueAccurateAndSourceStated).dutyApplies = .established ↔
      usesDataStatisticsSurveyResultsAbstractsQuotations = .established := by
  cases usesDataStatisticsSurveyResultsAbstractsQuotations <;> cases citationTrueAccurateAndSourceStated <;> decide

theorem art11_duty_negated_iff (usesDataStatisticsSurveyResultsAbstractsQuotations citationTrueAccurateAndSourceStated : FactStatus) :
    (art11Citation.expected usesDataStatisticsSurveyResultsAbstractsQuotations citationTrueAccurateAndSourceStated).dutyApplies = .negated ↔
      usesDataStatisticsSurveyResultsAbstractsQuotations = .negated := by
  cases usesDataStatisticsSurveyResultsAbstractsQuotations <;> cases citationTrueAccurateAndSourceStated <;> decide

theorem art11_duty_undetermined_iff (usesDataStatisticsSurveyResultsAbstractsQuotations citationTrueAccurateAndSourceStated : FactStatus) :
    (art11Citation.expected usesDataStatisticsSurveyResultsAbstractsQuotations citationTrueAccurateAndSourceStated).dutyApplies = .undetermined ↔
      usesDataStatisticsSurveyResultsAbstractsQuotations = .undetermined := by
  cases usesDataStatisticsSurveyResultsAbstractsQuotations <;> cases citationTrueAccurateAndSourceStated <;> decide

theorem art11_violation_iff (usesDataStatisticsSurveyResultsAbstractsQuotations citationTrueAccurateAndSourceStated : FactStatus) :
    (art11Citation.expected usesDataStatisticsSurveyResultsAbstractsQuotations citationTrueAccurateAndSourceStated).violated = .established ↔
      usesDataStatisticsSurveyResultsAbstractsQuotations = .established ∧ citationTrueAccurateAndSourceStated = .negated := by
  cases usesDataStatisticsSurveyResultsAbstractsQuotations <;> cases citationTrueAccurateAndSourceStated <;> decide

theorem art11_violation_negated_iff (usesDataStatisticsSurveyResultsAbstractsQuotations citationTrueAccurateAndSourceStated : FactStatus) :
    (art11Citation.expected usesDataStatisticsSurveyResultsAbstractsQuotations citationTrueAccurateAndSourceStated).violated = .negated ↔
      usesDataStatisticsSurveyResultsAbstractsQuotations = .negated ∨ citationTrueAccurateAndSourceStated = .established := by
  cases usesDataStatisticsSurveyResultsAbstractsQuotations <;> cases citationTrueAccurateAndSourceStated <;> decide

theorem art11_violation_undetermined_iff (usesDataStatisticsSurveyResultsAbstractsQuotations citationTrueAccurateAndSourceStated : FactStatus) :
    (art11Citation.expected usesDataStatisticsSurveyResultsAbstractsQuotations citationTrueAccurateAndSourceStated).violated = .undetermined ↔
      usesDataStatisticsSurveyResultsAbstractsQuotations ≠ .negated ∧ citationTrueAccurateAndSourceStated ≠ .established ∧
        (usesDataStatisticsSurveyResultsAbstractsQuotations = .undetermined ∨ citationTrueAccurateAndSourceStated = .undetermined) := by
  cases usesDataStatisticsSurveyResultsAbstractsQuotations <;> cases citationTrueAccurateAndSourceStated <;> decide

theorem art11_boundaries :
    (art11Citation.expected .established .negated).violated = .established ∧
    (art11Citation.expected .established .established).violated = .negated ∧
    (art11Citation.expected .negated .negated).violated = .negated ∧
    (art11Citation.expected .established .negated).dutyApplies = .established := by
  decide

theorem art11_unknown_boundaries :
    (art11Citation.expected .established .undetermined).violated = .undetermined ∧
    (art11Citation.expected .undetermined .negated).violated = .undetermined ∧
    (art11Citation.expected .undetermined .established).violated = .negated ∧
    (art11Citation.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第12条第1款：广告涉及专利产品或者专利方法时标明专利号和专利种类的义务与违反。 -/
@[legal_model] structure Art12PatentMarkingOutcome where
  /-- 广告涉及专利产品或者专利方法时标明专利号和专利种类的义务成立。 -/
  dutyApplies : FactStatus
  /-- 广告涉及专利产品或者专利方法而未标明专利号和专利种类。 -/
  violated : FactStatus

@[legal_model] def art12PatentMarking :
    LegalModel (FactStatus → FactStatus → Art12PatentMarkingOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 12, "1"⟩,
       "广告中涉及专利产品或者专利方法的，应当标明专利号和专利种类。"⟩
     methods := [.literal]
     conclusion := "广告中涉及专利产品或者专利方法（`advertisementInvolvesPatentProductOrMethod`）时，标明专利号和专利种类的义务（`dutyApplies`）成立；义务成立而未标明专利号和专利种类（`marksPatentNumberAndType` 明确否定）时违反（`violated`）成立；义务成立而是否标明未定时未定。"
     scopeNote := "只核第12条第1款广告涉及专利产品或者专利方法时标明专利号和专利种类的义务。广告是否涉及专利产品或者专利方法以及是否标明专利号和专利种类作为外部事实提供；第12条第2款不得谎称取得专利权见 `art12PatentClaim`，第12条第3款禁止使用未授予专利权的专利申请和已经终止、撤销、无效的专利作广告不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "广告中涉及专利产品或者专利方法",
       "标明专利号和专利种类"
     ] },
   fun advertisementInvolvesPatentProductOrMethod marksPatentNumberAndType =>
     { dutyApplies := advertisementInvolvesPatentProductOrMethod
       violated := advertisementInvolvesPatentProductOrMethod.and marksPatentNumberAndType.not }⟩

theorem art12_duty_iff (advertisementInvolvesPatentProductOrMethod marksPatentNumberAndType : FactStatus) :
    (art12PatentMarking.expected advertisementInvolvesPatentProductOrMethod marksPatentNumberAndType).dutyApplies = .established ↔
      advertisementInvolvesPatentProductOrMethod = .established := by
  cases advertisementInvolvesPatentProductOrMethod <;> cases marksPatentNumberAndType <;> decide

theorem art12_duty_negated_iff (advertisementInvolvesPatentProductOrMethod marksPatentNumberAndType : FactStatus) :
    (art12PatentMarking.expected advertisementInvolvesPatentProductOrMethod marksPatentNumberAndType).dutyApplies = .negated ↔
      advertisementInvolvesPatentProductOrMethod = .negated := by
  cases advertisementInvolvesPatentProductOrMethod <;> cases marksPatentNumberAndType <;> decide

theorem art12_duty_undetermined_iff (advertisementInvolvesPatentProductOrMethod marksPatentNumberAndType : FactStatus) :
    (art12PatentMarking.expected advertisementInvolvesPatentProductOrMethod marksPatentNumberAndType).dutyApplies = .undetermined ↔
      advertisementInvolvesPatentProductOrMethod = .undetermined := by
  cases advertisementInvolvesPatentProductOrMethod <;> cases marksPatentNumberAndType <;> decide

theorem art12_violation_iff (advertisementInvolvesPatentProductOrMethod marksPatentNumberAndType : FactStatus) :
    (art12PatentMarking.expected advertisementInvolvesPatentProductOrMethod marksPatentNumberAndType).violated = .established ↔
      advertisementInvolvesPatentProductOrMethod = .established ∧ marksPatentNumberAndType = .negated := by
  cases advertisementInvolvesPatentProductOrMethod <;> cases marksPatentNumberAndType <;> decide

theorem art12_violation_negated_iff (advertisementInvolvesPatentProductOrMethod marksPatentNumberAndType : FactStatus) :
    (art12PatentMarking.expected advertisementInvolvesPatentProductOrMethod marksPatentNumberAndType).violated = .negated ↔
      advertisementInvolvesPatentProductOrMethod = .negated ∨ marksPatentNumberAndType = .established := by
  cases advertisementInvolvesPatentProductOrMethod <;> cases marksPatentNumberAndType <;> decide

theorem art12_violation_undetermined_iff (advertisementInvolvesPatentProductOrMethod marksPatentNumberAndType : FactStatus) :
    (art12PatentMarking.expected advertisementInvolvesPatentProductOrMethod marksPatentNumberAndType).violated = .undetermined ↔
      advertisementInvolvesPatentProductOrMethod ≠ .negated ∧ marksPatentNumberAndType ≠ .established ∧
        (advertisementInvolvesPatentProductOrMethod = .undetermined ∨ marksPatentNumberAndType = .undetermined) := by
  cases advertisementInvolvesPatentProductOrMethod <;> cases marksPatentNumberAndType <;> decide

theorem art12_boundaries :
    (art12PatentMarking.expected .established .negated).violated = .established ∧
    (art12PatentMarking.expected .established .established).violated = .negated ∧
    (art12PatentMarking.expected .negated .negated).violated = .negated ∧
    (art12PatentMarking.expected .established .negated).dutyApplies = .established := by
  decide

theorem art12_unknown_boundaries :
    (art12PatentMarking.expected .established .undetermined).violated = .undetermined ∧
    (art12PatentMarking.expected .undetermined .negated).violated = .undetermined ∧
    (art12PatentMarking.expected .undetermined .established).violated = .negated ∧
    (art12PatentMarking.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第12条第2款：未取得专利权的，不得在广告中谎称取得专利权。 -/
@[legal_model] def art12PatentClaim :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 12, "2"⟩,
       "未取得专利权的，不得在广告中谎称取得专利权。"⟩
     methods := [.literal]
     conclusion := "广告（`advertisement`）谎称取得专利权（`claimsObtainedPatentWithoutHavingIt`）均确认时，违反第12条第2款禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第12条第2款未取得专利权不得在广告中谎称取得专利权的禁止。广告是否谎称取得专利权、是否实际取得专利权作为外部事实提供；第12条第1款标明专利号和专利种类见 `art12PatentMarking`，第12条第3款禁止使用未授予专利权的专利申请和已经终止、撤销、无效的专利作广告不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "广告谎称取得专利权",
       "广告所称专利未取得专利权"
     ] },
   fun advertisement claimsObtainedPatentWithoutHavingIt =>
     advertisement.and claimsObtainedPatentWithoutHavingIt⟩

theorem art12_claim_iff (advertisement claimsObtainedPatentWithoutHavingIt : FactStatus) :
    art12PatentClaim.expected advertisement claimsObtainedPatentWithoutHavingIt = .established ↔
      advertisement = .established ∧ claimsObtainedPatentWithoutHavingIt = .established := by
  cases advertisement <;> cases claimsObtainedPatentWithoutHavingIt <;> decide

theorem art12_claim_negated_iff (advertisement claimsObtainedPatentWithoutHavingIt : FactStatus) :
    art12PatentClaim.expected advertisement claimsObtainedPatentWithoutHavingIt = .negated ↔
      advertisement = .negated ∨ claimsObtainedPatentWithoutHavingIt = .negated := by
  cases advertisement <;> cases claimsObtainedPatentWithoutHavingIt <;> decide

theorem art12_claim_undetermined_iff (advertisement claimsObtainedPatentWithoutHavingIt : FactStatus) :
    art12PatentClaim.expected advertisement claimsObtainedPatentWithoutHavingIt = .undetermined ↔
      advertisement ≠ .negated ∧ claimsObtainedPatentWithoutHavingIt ≠ .negated ∧
        (advertisement = .undetermined ∨ claimsObtainedPatentWithoutHavingIt = .undetermined) := by
  cases advertisement <;> cases claimsObtainedPatentWithoutHavingIt <;> decide

theorem art12_claim_boundaries :
    art12PatentClaim.expected .established .established = .established ∧
    art12PatentClaim.expected .established .negated = .negated ∧
    art12PatentClaim.expected .negated .established = .negated ∧
    art12PatentClaim.expected .negated .negated = .negated := by
  decide

theorem art12_claim_unknown_boundaries :
    art12PatentClaim.expected .established .undetermined = .undetermined ∧
    art12PatentClaim.expected .undetermined .established = .undetermined ∧
    art12PatentClaim.expected .negated .undetermined = .negated ∧
    art12PatentClaim.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第13条：广告不得贬低其他生产经营者的商品或者服务。 -/
@[legal_model] def art13Disparagement :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 13, "1"⟩,
       "广告不得贬低其他生产经营者的商品或者服务。"⟩
     methods := [.literal]
     conclusion := "广告（`advertisement`）贬低其他生产经营者的商品或者服务（`disparagesOtherOperatorsGoodsOrServices`）均确认时，违反第13条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第13条广告不得贬低其他生产经营者商品或者服务的禁止。广告是否贬低其他生产经营者的商品或者服务作为外部事实提供；比较广告的具体边界与法律责任条款不在本模型展开。"
     externalFacts := [
       "广告贬低其他生产经营者的商品或者服务"
     ] },
   fun advertisement disparagesOtherOperatorsGoodsOrServices =>
     advertisement.and disparagesOtherOperatorsGoodsOrServices⟩

theorem art13_iff (advertisement disparagesOtherOperatorsGoodsOrServices : FactStatus) :
    art13Disparagement.expected advertisement disparagesOtherOperatorsGoodsOrServices = .established ↔
      advertisement = .established ∧ disparagesOtherOperatorsGoodsOrServices = .established := by
  cases advertisement <;> cases disparagesOtherOperatorsGoodsOrServices <;> decide

theorem art13_negated_iff (advertisement disparagesOtherOperatorsGoodsOrServices : FactStatus) :
    art13Disparagement.expected advertisement disparagesOtherOperatorsGoodsOrServices = .negated ↔
      advertisement = .negated ∨ disparagesOtherOperatorsGoodsOrServices = .negated := by
  cases advertisement <;> cases disparagesOtherOperatorsGoodsOrServices <;> decide

theorem art13_undetermined_iff (advertisement disparagesOtherOperatorsGoodsOrServices : FactStatus) :
    art13Disparagement.expected advertisement disparagesOtherOperatorsGoodsOrServices = .undetermined ↔
      advertisement ≠ .negated ∧ disparagesOtherOperatorsGoodsOrServices ≠ .negated ∧
        (advertisement = .undetermined ∨ disparagesOtherOperatorsGoodsOrServices = .undetermined) := by
  cases advertisement <;> cases disparagesOtherOperatorsGoodsOrServices <;> decide

theorem art13_boundaries :
    art13Disparagement.expected .established .established = .established ∧
    art13Disparagement.expected .established .negated = .negated ∧
    art13Disparagement.expected .negated .established = .negated ∧
    art13Disparagement.expected .negated .negated = .negated := by
  decide

theorem art13_unknown_boundaries :
    art13Disparagement.expected .established .undetermined = .undetermined ∧
    art13Disparagement.expected .undetermined .established = .undetermined ∧
    art13Disparagement.expected .negated .undetermined = .negated ∧
    art13Disparagement.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第14条第1款：广告应当具有可识别性，能够使消费者辨明其为广告的义务与违反。 -/
@[legal_model] structure Art14IdentifiabilityOutcome where
  /-- 广告具有可识别性、使消费者能够辨明其为广告的义务成立。 -/
  dutyApplies : FactStatus
  /-- 发布的广告不具有可识别性、消费者不能辨明其为广告。 -/
  violated : FactStatus

@[legal_model] def art14Identifiability :
    LegalModel (FactStatus → FactStatus → Art14IdentifiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 14, "1"⟩,
       "广告应当具有可识别性，能够使消费者辨明其为广告。"⟩
     methods := [.literal]
     conclusion := "发布商业广告（`commercialAdvertisementPublished`）时，广告具有可识别性、能够使消费者辨明其为广告的义务（`dutyApplies`）成立；义务成立而广告不具有可识别性、消费者不能辨明其为广告（`identifiableAsAdvertisement` 明确否定）时违反（`violated`）成立；义务成立而是否具有可识别性未定时未定。"
     scopeNote := "只核第14条第1款广告具有可识别性、能够使消费者辨明其为广告的义务。是否发布商业广告以及广告是否具有可识别性、消费者能否辨明作为外部事实提供；第14条第2款大众传播媒介不得以新闻报道形式变相发布广告且应当显著标明“广告”、第14条第3款广播电台、电视台发布广告的时长方式规定与明显提示义务不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "发布商业广告",
       "广告具有可识别性，能够使消费者辨明其为广告"
     ] },
   fun commercialAdvertisementPublished identifiableAsAdvertisement =>
     { dutyApplies := commercialAdvertisementPublished
       violated := commercialAdvertisementPublished.and identifiableAsAdvertisement.not }⟩

theorem art14_duty_iff (commercialAdvertisementPublished identifiableAsAdvertisement : FactStatus) :
    (art14Identifiability.expected commercialAdvertisementPublished identifiableAsAdvertisement).dutyApplies = .established ↔
      commercialAdvertisementPublished = .established := by
  cases commercialAdvertisementPublished <;> cases identifiableAsAdvertisement <;> decide

theorem art14_duty_negated_iff (commercialAdvertisementPublished identifiableAsAdvertisement : FactStatus) :
    (art14Identifiability.expected commercialAdvertisementPublished identifiableAsAdvertisement).dutyApplies = .negated ↔
      commercialAdvertisementPublished = .negated := by
  cases commercialAdvertisementPublished <;> cases identifiableAsAdvertisement <;> decide

theorem art14_duty_undetermined_iff (commercialAdvertisementPublished identifiableAsAdvertisement : FactStatus) :
    (art14Identifiability.expected commercialAdvertisementPublished identifiableAsAdvertisement).dutyApplies = .undetermined ↔
      commercialAdvertisementPublished = .undetermined := by
  cases commercialAdvertisementPublished <;> cases identifiableAsAdvertisement <;> decide

theorem art14_violation_iff (commercialAdvertisementPublished identifiableAsAdvertisement : FactStatus) :
    (art14Identifiability.expected commercialAdvertisementPublished identifiableAsAdvertisement).violated = .established ↔
      commercialAdvertisementPublished = .established ∧ identifiableAsAdvertisement = .negated := by
  cases commercialAdvertisementPublished <;> cases identifiableAsAdvertisement <;> decide

theorem art14_violation_negated_iff (commercialAdvertisementPublished identifiableAsAdvertisement : FactStatus) :
    (art14Identifiability.expected commercialAdvertisementPublished identifiableAsAdvertisement).violated = .negated ↔
      commercialAdvertisementPublished = .negated ∨ identifiableAsAdvertisement = .established := by
  cases commercialAdvertisementPublished <;> cases identifiableAsAdvertisement <;> decide

theorem art14_violation_undetermined_iff (commercialAdvertisementPublished identifiableAsAdvertisement : FactStatus) :
    (art14Identifiability.expected commercialAdvertisementPublished identifiableAsAdvertisement).violated = .undetermined ↔
      commercialAdvertisementPublished ≠ .negated ∧ identifiableAsAdvertisement ≠ .established ∧
        (commercialAdvertisementPublished = .undetermined ∨ identifiableAsAdvertisement = .undetermined) := by
  cases commercialAdvertisementPublished <;> cases identifiableAsAdvertisement <;> decide

theorem art14_boundaries :
    (art14Identifiability.expected .established .negated).violated = .established ∧
    (art14Identifiability.expected .established .established).violated = .negated ∧
    (art14Identifiability.expected .negated .negated).violated = .negated ∧
    (art14Identifiability.expected .established .negated).dutyApplies = .established := by
  decide

theorem art14_unknown_boundaries :
    (art14Identifiability.expected .established .undetermined).violated = .undetermined ∧
    (art14Identifiability.expected .undetermined .negated).violated = .undetermined ∧
    (art14Identifiability.expected .undetermined .established).violated = .negated ∧
    (art14Identifiability.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第17条：除医疗、药品、医疗器械广告外，禁止其他广告涉及疾病治疗功能，并不得使用医疗用语或者易与药品、医疗器械相混淆的用语。 -/
@[legal_model] def art17DiseaseTreatment :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 17, "1"⟩,
       "除医疗、药品、医疗器械广告外，禁止其他任何广告涉及疾病治疗功能，并不得使用医疗用语或者易使推销的商品与药品、医疗器械相混淆的用语。"⟩
     methods := [.literal]
     conclusion := "医疗、药品、医疗器械广告以外的广告（`nonMedicalDrugDeviceAdvertisement`）涉及疾病治疗功能（`involvesDiseaseTreatmentFunction`）或者使用医疗用语、易使推销的商品与药品、医疗器械相混淆的用语（`usesMedicalTermsOrConfusingTerms`）确认时，违反第17条禁止成立；广告主体明确否定或者涉及疾病治疗功能、使用医疗用语均明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第17条除医疗、药品、医疗器械广告外禁止其他广告涉及疾病治疗功能、使用医疗用语或者易与药品、医疗器械相混淆用语的禁止。广告是否属于医疗、药品、医疗器械广告以外的广告，是否涉及疾病治疗功能以及是否使用医疗用语或者易混淆用语作为外部事实提供；第16条医疗、药品、医疗器械广告的具体准则不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "广告属于医疗、药品、医疗器械广告以外的广告",
       "广告涉及疾病治疗功能",
       "广告使用医疗用语或者易使推销的商品与药品、医疗器械相混淆的用语"
     ] },
   fun nonMedicalDrugDeviceAdvertisement involvesDiseaseTreatmentFunction usesMedicalTermsOrConfusingTerms =>
     nonMedicalDrugDeviceAdvertisement.and (involvesDiseaseTreatmentFunction.or usesMedicalTermsOrConfusingTerms)⟩

theorem art17_iff (nonMedicalDrugDeviceAdvertisement involvesDiseaseTreatmentFunction usesMedicalTermsOrConfusingTerms : FactStatus) :
    art17DiseaseTreatment.expected nonMedicalDrugDeviceAdvertisement involvesDiseaseTreatmentFunction usesMedicalTermsOrConfusingTerms = .established ↔
      nonMedicalDrugDeviceAdvertisement = .established ∧ (involvesDiseaseTreatmentFunction = .established ∨ usesMedicalTermsOrConfusingTerms = .established) := by
  cases nonMedicalDrugDeviceAdvertisement <;> cases involvesDiseaseTreatmentFunction <;> cases usesMedicalTermsOrConfusingTerms <;> decide

theorem art17_negated_iff (nonMedicalDrugDeviceAdvertisement involvesDiseaseTreatmentFunction usesMedicalTermsOrConfusingTerms : FactStatus) :
    art17DiseaseTreatment.expected nonMedicalDrugDeviceAdvertisement involvesDiseaseTreatmentFunction usesMedicalTermsOrConfusingTerms = .negated ↔
      nonMedicalDrugDeviceAdvertisement = .negated ∨ (involvesDiseaseTreatmentFunction = .negated ∧ usesMedicalTermsOrConfusingTerms = .negated) := by
  cases nonMedicalDrugDeviceAdvertisement <;> cases involvesDiseaseTreatmentFunction <;> cases usesMedicalTermsOrConfusingTerms <;> decide

theorem art17_undetermined_iff (nonMedicalDrugDeviceAdvertisement involvesDiseaseTreatmentFunction usesMedicalTermsOrConfusingTerms : FactStatus) :
    art17DiseaseTreatment.expected nonMedicalDrugDeviceAdvertisement involvesDiseaseTreatmentFunction usesMedicalTermsOrConfusingTerms = .undetermined ↔
      nonMedicalDrugDeviceAdvertisement ≠ .negated ∧ (involvesDiseaseTreatmentFunction ≠ .negated ∨ usesMedicalTermsOrConfusingTerms ≠ .negated) ∧
        (nonMedicalDrugDeviceAdvertisement = .undetermined ∨ (involvesDiseaseTreatmentFunction = .undetermined ∧ usesMedicalTermsOrConfusingTerms ≠ .established) ∨ (usesMedicalTermsOrConfusingTerms = .undetermined ∧ involvesDiseaseTreatmentFunction ≠ .established)) := by
  cases nonMedicalDrugDeviceAdvertisement <;> cases involvesDiseaseTreatmentFunction <;> cases usesMedicalTermsOrConfusingTerms <;> decide

theorem art17_boundaries :
    art17DiseaseTreatment.expected .established .negated .negated = .negated ∧
    art17DiseaseTreatment.expected .established .established .negated = .established ∧
    art17DiseaseTreatment.expected .negated .established .established = .negated ∧
    art17DiseaseTreatment.expected .established .negated .established = .established := by
  decide

theorem art17_unknown_boundaries :
    art17DiseaseTreatment.expected .established .undetermined .negated = .undetermined ∧
    art17DiseaseTreatment.expected .undetermined .established .negated = .undetermined ∧
    art17DiseaseTreatment.expected .established .undetermined .established = .established ∧
    art17DiseaseTreatment.expected .negated .undetermined .undetermined = .negated := by
  decide

/-- 第19条：广播电台、电视台、报刊音像出版单位、互联网信息服务提供者不得以介绍健康、养生知识等形式变相发布医疗、药品、医疗器械、保健食品广告。 -/
@[legal_model] def art19DisguisedMedicalAd :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 19, "1"⟩,
       "广播电台、电视台、报刊音像出版单位、互联网信息服务提供者不得以介绍健康、养生知识等形式变相发布医疗、药品、医疗器械、保健食品广告。"⟩
     methods := [.literal]
     conclusion := "广播电台、电视台、报刊音像出版单位或者互联网信息服务提供者（`mediaOrInternetInformationProvider`）以介绍健康、养生知识等形式变相发布医疗、药品、医疗器械、保健食品广告（`disguisedlyPublishesMedicalHealthAd`）均确认时，违反第19条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第19条禁止以介绍健康、养生知识等形式变相发布医疗、药品、医疗器械、保健食品广告。发布主体是否属于广播电台、电视台、报刊音像出版单位或者互联网信息服务提供者，以及是否以介绍健康、养生知识等形式变相发布相关广告作为外部事实提供；相关广告本身的审批与内容准则不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "主体属于广播电台、电视台、报刊音像出版单位或者互联网信息服务提供者",
       "以介绍健康、养生知识等形式变相发布医疗、药品、医疗器械、保健食品广告"
     ] },
   fun mediaOrInternetInformationProvider disguisedlyPublishesMedicalHealthAd =>
     mediaOrInternetInformationProvider.and disguisedlyPublishesMedicalHealthAd⟩

theorem art19_iff (mediaOrInternetInformationProvider disguisedlyPublishesMedicalHealthAd : FactStatus) :
    art19DisguisedMedicalAd.expected mediaOrInternetInformationProvider disguisedlyPublishesMedicalHealthAd = .established ↔
      mediaOrInternetInformationProvider = .established ∧ disguisedlyPublishesMedicalHealthAd = .established := by
  cases mediaOrInternetInformationProvider <;> cases disguisedlyPublishesMedicalHealthAd <;> decide

theorem art19_negated_iff (mediaOrInternetInformationProvider disguisedlyPublishesMedicalHealthAd : FactStatus) :
    art19DisguisedMedicalAd.expected mediaOrInternetInformationProvider disguisedlyPublishesMedicalHealthAd = .negated ↔
      mediaOrInternetInformationProvider = .negated ∨ disguisedlyPublishesMedicalHealthAd = .negated := by
  cases mediaOrInternetInformationProvider <;> cases disguisedlyPublishesMedicalHealthAd <;> decide

theorem art19_undetermined_iff (mediaOrInternetInformationProvider disguisedlyPublishesMedicalHealthAd : FactStatus) :
    art19DisguisedMedicalAd.expected mediaOrInternetInformationProvider disguisedlyPublishesMedicalHealthAd = .undetermined ↔
      mediaOrInternetInformationProvider ≠ .negated ∧ disguisedlyPublishesMedicalHealthAd ≠ .negated ∧
        (mediaOrInternetInformationProvider = .undetermined ∨ disguisedlyPublishesMedicalHealthAd = .undetermined) := by
  cases mediaOrInternetInformationProvider <;> cases disguisedlyPublishesMedicalHealthAd <;> decide

theorem art19_boundaries :
    art19DisguisedMedicalAd.expected .established .established = .established ∧
    art19DisguisedMedicalAd.expected .established .negated = .negated ∧
    art19DisguisedMedicalAd.expected .negated .established = .negated ∧
    art19DisguisedMedicalAd.expected .negated .negated = .negated := by
  decide

theorem art19_unknown_boundaries :
    art19DisguisedMedicalAd.expected .established .undetermined = .undetermined ∧
    art19DisguisedMedicalAd.expected .undetermined .established = .undetermined ∧
    art19DisguisedMedicalAd.expected .negated .undetermined = .negated ∧
    art19DisguisedMedicalAd.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第20条：禁止在大众传播媒介或者公共场所发布声称全部或者部分替代母乳的婴儿乳制品、饮料和其他食品广告。 -/
@[legal_model] def art20BreastMilkSubstitute :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 20, "1"⟩,
       "禁止在大众传播媒介或者公共场所发布声称全部或者部分替代母乳的婴儿乳制品、饮料和其他食品广告。"⟩
     methods := [.literal]
     conclusion := "声称全部或者部分替代母乳的婴儿乳制品、饮料和其他食品广告（`breastMilkSubstituteInfantFoodAd`）在大众传播媒介或者公共场所发布（`publishedInMassMediaOrPublicPlace`）均确认时，违反第20条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第20条禁止在大众传播媒介或者公共场所发布声称全部或者部分替代母乳的婴儿乳制品、饮料和其他食品广告。广告是否属于声称全部或者部分替代母乳的婴儿乳制品、饮料和其他食品广告，以及是否在大众传播媒介或者公共场所发布作为外部事实提供；法律责任条款不在本模型展开。"
     externalFacts := [
       "广告为声称全部或者部分替代母乳的婴儿乳制品、饮料或者其他食品广告",
       "广告在大众传播媒介或者公共场所发布"
     ] },
   fun breastMilkSubstituteInfantFoodAd publishedInMassMediaOrPublicPlace =>
     breastMilkSubstituteInfantFoodAd.and publishedInMassMediaOrPublicPlace⟩

theorem art20_iff (breastMilkSubstituteInfantFoodAd publishedInMassMediaOrPublicPlace : FactStatus) :
    art20BreastMilkSubstitute.expected breastMilkSubstituteInfantFoodAd publishedInMassMediaOrPublicPlace = .established ↔
      breastMilkSubstituteInfantFoodAd = .established ∧ publishedInMassMediaOrPublicPlace = .established := by
  cases breastMilkSubstituteInfantFoodAd <;> cases publishedInMassMediaOrPublicPlace <;> decide

theorem art20_negated_iff (breastMilkSubstituteInfantFoodAd publishedInMassMediaOrPublicPlace : FactStatus) :
    art20BreastMilkSubstitute.expected breastMilkSubstituteInfantFoodAd publishedInMassMediaOrPublicPlace = .negated ↔
      breastMilkSubstituteInfantFoodAd = .negated ∨ publishedInMassMediaOrPublicPlace = .negated := by
  cases breastMilkSubstituteInfantFoodAd <;> cases publishedInMassMediaOrPublicPlace <;> decide

theorem art20_undetermined_iff (breastMilkSubstituteInfantFoodAd publishedInMassMediaOrPublicPlace : FactStatus) :
    art20BreastMilkSubstitute.expected breastMilkSubstituteInfantFoodAd publishedInMassMediaOrPublicPlace = .undetermined ↔
      breastMilkSubstituteInfantFoodAd ≠ .negated ∧ publishedInMassMediaOrPublicPlace ≠ .negated ∧
        (breastMilkSubstituteInfantFoodAd = .undetermined ∨ publishedInMassMediaOrPublicPlace = .undetermined) := by
  cases breastMilkSubstituteInfantFoodAd <;> cases publishedInMassMediaOrPublicPlace <;> decide

theorem art20_boundaries :
    art20BreastMilkSubstitute.expected .established .established = .established ∧
    art20BreastMilkSubstitute.expected .established .negated = .negated ∧
    art20BreastMilkSubstitute.expected .negated .established = .negated ∧
    art20BreastMilkSubstitute.expected .negated .negated = .negated := by
  decide

theorem art20_unknown_boundaries :
    art20BreastMilkSubstitute.expected .established .undetermined = .undetermined ∧
    art20BreastMilkSubstitute.expected .undetermined .established = .undetermined ∧
    art20BreastMilkSubstitute.expected .negated .undetermined = .negated ∧
    art20BreastMilkSubstitute.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第21条：农药、兽药、饲料和饲料添加剂广告不得含有表示功效、安全性的断言或者保证等所列内容。 -/
@[legal_model] def art21AgriculturalInput :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 21, "1"⟩,
       "农药、兽药、饲料和饲料添加剂广告不得含有下列内容：（一）表示功效、安全性的断言或者保证；（二）利用科研单位、学术机构、技术推广机构、行业协会或者专业人士、用户的名义或者形象作推荐、证明；（三）说明有效率；（四）违反安全使用规程的文字、语言或者画面；（五）法律、行政法规规定禁止的其他内容。"⟩
     methods := [.literal]
     conclusion := "农药、兽药、饲料和饲料添加剂广告（`pesticideVeterinaryDrugFeedOrAdditiveAd`）含有第21条所列内容之一（`containsArticle21ProhibitedContent`）均确认时，违反第21条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第21条农药、兽药、饲料和饲料添加剂广告不得含有表示功效、安全性的断言或者保证，利用科研单位、学术机构、技术推广机构、行业协会或者专业人士、用户的名义或者形象作推荐、证明，说明有效率，违反安全使用规程的文字、语言或者画面，以及法律、行政法规规定禁止的其他内容的禁止。广告类型与是否含有上述内容作为外部事实提供；法律责任条款不在本模型展开。"
     externalFacts := [
       "广告为农药、兽药、饲料或者饲料添加剂广告",
       "广告含有表示功效或者安全性的断言或者保证、利用科研单位等名义或者形象作推荐证明、说明有效率、违反安全使用规程的文字语言或者画面、法律行政法规规定禁止的其他内容之一"
     ] },
   fun pesticideVeterinaryDrugFeedOrAdditiveAd containsArticle21ProhibitedContent =>
     pesticideVeterinaryDrugFeedOrAdditiveAd.and containsArticle21ProhibitedContent⟩

theorem art21_iff (pesticideVeterinaryDrugFeedOrAdditiveAd containsArticle21ProhibitedContent : FactStatus) :
    art21AgriculturalInput.expected pesticideVeterinaryDrugFeedOrAdditiveAd containsArticle21ProhibitedContent = .established ↔
      pesticideVeterinaryDrugFeedOrAdditiveAd = .established ∧ containsArticle21ProhibitedContent = .established := by
  cases pesticideVeterinaryDrugFeedOrAdditiveAd <;> cases containsArticle21ProhibitedContent <;> decide

theorem art21_negated_iff (pesticideVeterinaryDrugFeedOrAdditiveAd containsArticle21ProhibitedContent : FactStatus) :
    art21AgriculturalInput.expected pesticideVeterinaryDrugFeedOrAdditiveAd containsArticle21ProhibitedContent = .negated ↔
      pesticideVeterinaryDrugFeedOrAdditiveAd = .negated ∨ containsArticle21ProhibitedContent = .negated := by
  cases pesticideVeterinaryDrugFeedOrAdditiveAd <;> cases containsArticle21ProhibitedContent <;> decide

theorem art21_undetermined_iff (pesticideVeterinaryDrugFeedOrAdditiveAd containsArticle21ProhibitedContent : FactStatus) :
    art21AgriculturalInput.expected pesticideVeterinaryDrugFeedOrAdditiveAd containsArticle21ProhibitedContent = .undetermined ↔
      pesticideVeterinaryDrugFeedOrAdditiveAd ≠ .negated ∧ containsArticle21ProhibitedContent ≠ .negated ∧
        (pesticideVeterinaryDrugFeedOrAdditiveAd = .undetermined ∨ containsArticle21ProhibitedContent = .undetermined) := by
  cases pesticideVeterinaryDrugFeedOrAdditiveAd <;> cases containsArticle21ProhibitedContent <;> decide

theorem art21_boundaries :
    art21AgriculturalInput.expected .established .established = .established ∧
    art21AgriculturalInput.expected .established .negated = .negated ∧
    art21AgriculturalInput.expected .negated .established = .negated ∧
    art21AgriculturalInput.expected .negated .negated = .negated := by
  decide

theorem art21_unknown_boundaries :
    art21AgriculturalInput.expected .established .undetermined = .undetermined ∧
    art21AgriculturalInput.expected .undetermined .established = .undetermined ∧
    art21AgriculturalInput.expected .negated .undetermined = .negated ∧
    art21AgriculturalInput.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第23条：酒类广告不得含有诱导、怂恿饮酒或者宣传无节制饮酒等所列内容。 -/
@[legal_model] def art23Alcohol :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 23, "1"⟩,
       "酒类广告不得含有下列内容：（一）诱导、怂恿饮酒或者宣传无节制饮酒；（二）出现饮酒的动作；（三）表现驾驶车、船、飞机等活动；（四）明示或者暗示饮酒有消除紧张和焦虑、增加体力等功效。"⟩
     methods := [.literal]
     conclusion := "酒类广告（`alcoholAd`）含有第23条所列内容之一（`containsArticle23ProhibitedContent`）均确认时，违反第23条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第23条酒类广告不得含有诱导、怂恿饮酒或者宣传无节制饮酒，出现饮酒的动作，表现驾驶车、船、飞机等活动，明示或者暗示饮酒有消除紧张和焦虑、增加体力等功效的内容的禁止。广告是否属于酒类广告以及是否含有上述内容作为外部事实提供；酒类广告的其他限制与法律责任条款不在本模型展开。"
     externalFacts := [
       "广告为酒类广告",
       "广告含有诱导或者怂恿饮酒、宣传无节制饮酒、出现饮酒动作、表现驾驶车船飞机等活动、明示或者暗示饮酒有消除紧张焦虑或者增加体力等功效的内容之一"
     ] },
   fun alcoholAd containsArticle23ProhibitedContent =>
     alcoholAd.and containsArticle23ProhibitedContent⟩

theorem art23_iff (alcoholAd containsArticle23ProhibitedContent : FactStatus) :
    art23Alcohol.expected alcoholAd containsArticle23ProhibitedContent = .established ↔
      alcoholAd = .established ∧ containsArticle23ProhibitedContent = .established := by
  cases alcoholAd <;> cases containsArticle23ProhibitedContent <;> decide

theorem art23_negated_iff (alcoholAd containsArticle23ProhibitedContent : FactStatus) :
    art23Alcohol.expected alcoholAd containsArticle23ProhibitedContent = .negated ↔
      alcoholAd = .negated ∨ containsArticle23ProhibitedContent = .negated := by
  cases alcoholAd <;> cases containsArticle23ProhibitedContent <;> decide

theorem art23_undetermined_iff (alcoholAd containsArticle23ProhibitedContent : FactStatus) :
    art23Alcohol.expected alcoholAd containsArticle23ProhibitedContent = .undetermined ↔
      alcoholAd ≠ .negated ∧ containsArticle23ProhibitedContent ≠ .negated ∧
        (alcoholAd = .undetermined ∨ containsArticle23ProhibitedContent = .undetermined) := by
  cases alcoholAd <;> cases containsArticle23ProhibitedContent <;> decide

theorem art23_boundaries :
    art23Alcohol.expected .established .established = .established ∧
    art23Alcohol.expected .established .negated = .negated ∧
    art23Alcohol.expected .negated .established = .negated ∧
    art23Alcohol.expected .negated .negated = .negated := by
  decide

theorem art23_unknown_boundaries :
    art23Alcohol.expected .established .undetermined = .undetermined ∧
    art23Alcohol.expected .undetermined .established = .undetermined ∧
    art23Alcohol.expected .negated .undetermined = .negated ∧
    art23Alcohol.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第24条：教育、培训广告不得含有对升学、通过考试、获得学位学历或者合格证书或者培训效果作出保证性承诺等所列内容。 -/
@[legal_model] def art24EducationTraining :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 24, "1"⟩,
       "教育、培训广告不得含有下列内容：（一）对升学、通过考试、获得学位学历或者合格证书，或者对教育、培训的效果作出明示或者暗示的保证性承诺；（二）明示或者暗示有相关考试机构或者其工作人员、考试命题人员参与教育、培训；（三）利用科研单位、学术机构、教育机构、行业协会、专业人士、受益者的名义或者形象作推荐、证明。"⟩
     methods := [.literal]
     conclusion := "教育、培训广告（`educationOrTrainingAd`）含有第24条所列内容之一（`containsArticle24ProhibitedContent`）均确认时，违反第24条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第24条教育、培训广告不得含有对升学、通过考试、获得学位学历或者合格证书或者对教育、培训效果作出明示或者暗示保证性承诺，明示或者暗示相关考试机构或者其工作人员、考试命题人员参与教育、培训，利用科研单位、学术机构、教育机构、行业协会、专业人士、受益者的名义或者形象作推荐、证明的内容的禁止。广告是否属于教育、培训广告以及是否含有上述内容作为外部事实提供；法律责任条款不在本模型展开。"
     externalFacts := [
       "广告为教育、培训广告",
       "广告含有对升学、通过考试、获得学位学历或者合格证书或者对教育、培训效果作出保证性承诺、明示或者暗示考试机构或者其工作人员、考试命题人员参与教育、培训、利用科研单位、学术机构、教育机构、行业协会、专业人士、受益者的名义或者形象作推荐证明的内容之一"
     ] },
   fun educationOrTrainingAd containsArticle24ProhibitedContent =>
     educationOrTrainingAd.and containsArticle24ProhibitedContent⟩

theorem art24_iff (educationOrTrainingAd containsArticle24ProhibitedContent : FactStatus) :
    art24EducationTraining.expected educationOrTrainingAd containsArticle24ProhibitedContent = .established ↔
      educationOrTrainingAd = .established ∧ containsArticle24ProhibitedContent = .established := by
  cases educationOrTrainingAd <;> cases containsArticle24ProhibitedContent <;> decide

theorem art24_negated_iff (educationOrTrainingAd containsArticle24ProhibitedContent : FactStatus) :
    art24EducationTraining.expected educationOrTrainingAd containsArticle24ProhibitedContent = .negated ↔
      educationOrTrainingAd = .negated ∨ containsArticle24ProhibitedContent = .negated := by
  cases educationOrTrainingAd <;> cases containsArticle24ProhibitedContent <;> decide

theorem art24_undetermined_iff (educationOrTrainingAd containsArticle24ProhibitedContent : FactStatus) :
    art24EducationTraining.expected educationOrTrainingAd containsArticle24ProhibitedContent = .undetermined ↔
      educationOrTrainingAd ≠ .negated ∧ containsArticle24ProhibitedContent ≠ .negated ∧
        (educationOrTrainingAd = .undetermined ∨ containsArticle24ProhibitedContent = .undetermined) := by
  cases educationOrTrainingAd <;> cases containsArticle24ProhibitedContent <;> decide

theorem art24_boundaries :
    art24EducationTraining.expected .established .established = .established ∧
    art24EducationTraining.expected .established .negated = .negated ∧
    art24EducationTraining.expected .negated .established = .negated ∧
    art24EducationTraining.expected .negated .negated = .negated := by
  decide

theorem art24_unknown_boundaries :
    art24EducationTraining.expected .established .undetermined = .undetermined ∧
    art24EducationTraining.expected .undetermined .established = .undetermined ∧
    art24EducationTraining.expected .negated .undetermined = .negated ∧
    art24EducationTraining.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第25条：招商等有投资回报预期的商品或者服务广告应当合理提示风险并不得含有保本、无风险或者保收益等保证性承诺等内容的义务与违反。 -/
@[legal_model] structure Art25InvestmentReturnOutcome where
  /-- 招商等有投资回报预期广告合理提示风险并避免禁止内容的义务成立。 -/
  dutyApplies : FactStatus
  /-- 招商等有投资回报预期广告未合理提示风险或者含有禁止内容。 -/
  violated : FactStatus

@[legal_model] def art25InvestmentReturn :
    LegalModel (FactStatus → FactStatus → Art25InvestmentReturnOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 25, "1"⟩,
       "招商等有投资回报预期的商品或者服务广告，应当对可能存在的风险以及风险责任承担有合理提示或者警示，并不得含有下列内容：（一）对未来效果、收益或者与其相关的情况作出保证性承诺，明示或者暗示保本、无风险或者保收益等，国家另有规定的除外；（二）利用学术机构、行业协会、专业人士、受益者的名义或者形象作推荐、证明。"⟩
     methods := [.literal]
     conclusion := "招商等有投资回报预期的商品或者服务广告（`investmentReturnExpectationAd`）时，对可能存在的风险以及风险责任承担作出合理提示或者警示，并且不含有对未来效果、收益作出保证性承诺或者明示、暗示保本、无风险、保收益以及利用学术机构、行业协会、专业人士、受益者的名义或者形象作推荐、证明内容的义务（`dutyApplies`）成立；义务成立而未合理提示风险或者含有上述禁止内容（`riskWarningAndNoProhibitedInvestmentContent` 明确否定）时违反（`violated`）成立；义务成立而是否合理提示、是否含有禁止内容未定时未定。"
     scopeNote := "只核第25条招商等有投资回报预期的商品或者服务广告的风险提示警示义务与禁止保证性承诺和特定推荐证明内容的义务。广告是否属于招商等有投资回报预期的商品或者服务广告、是否作出合理风险提示以及是否含有禁止内容作为外部事实提供；国家另有规定除外情形作为外部事实提供；法律责任条款不在本模型展开。"
     externalFacts := [
       "广告为招商等有投资回报预期的商品或者服务广告",
       "广告对可能存在的风险以及风险责任承担作出合理提示或者警示，且不含有未来效果、收益保证性承诺或者明示、暗示保本、无风险、保收益以及利用学术机构、行业协会、专业人士、受益者名义或者形象作推荐、证明的内容"
     ] },
   fun investmentReturnExpectationAd riskWarningAndNoProhibitedInvestmentContent =>
     { dutyApplies := investmentReturnExpectationAd
       violated := investmentReturnExpectationAd.and riskWarningAndNoProhibitedInvestmentContent.not }⟩

theorem art25_duty_iff (investmentReturnExpectationAd riskWarningAndNoProhibitedInvestmentContent : FactStatus) :
    (art25InvestmentReturn.expected investmentReturnExpectationAd riskWarningAndNoProhibitedInvestmentContent).dutyApplies = .established ↔
      investmentReturnExpectationAd = .established := by
  cases investmentReturnExpectationAd <;> cases riskWarningAndNoProhibitedInvestmentContent <;> decide

theorem art25_duty_negated_iff (investmentReturnExpectationAd riskWarningAndNoProhibitedInvestmentContent : FactStatus) :
    (art25InvestmentReturn.expected investmentReturnExpectationAd riskWarningAndNoProhibitedInvestmentContent).dutyApplies = .negated ↔
      investmentReturnExpectationAd = .negated := by
  cases investmentReturnExpectationAd <;> cases riskWarningAndNoProhibitedInvestmentContent <;> decide

theorem art25_duty_undetermined_iff (investmentReturnExpectationAd riskWarningAndNoProhibitedInvestmentContent : FactStatus) :
    (art25InvestmentReturn.expected investmentReturnExpectationAd riskWarningAndNoProhibitedInvestmentContent).dutyApplies = .undetermined ↔
      investmentReturnExpectationAd = .undetermined := by
  cases investmentReturnExpectationAd <;> cases riskWarningAndNoProhibitedInvestmentContent <;> decide

theorem art25_violation_iff (investmentReturnExpectationAd riskWarningAndNoProhibitedInvestmentContent : FactStatus) :
    (art25InvestmentReturn.expected investmentReturnExpectationAd riskWarningAndNoProhibitedInvestmentContent).violated = .established ↔
      investmentReturnExpectationAd = .established ∧ riskWarningAndNoProhibitedInvestmentContent = .negated := by
  cases investmentReturnExpectationAd <;> cases riskWarningAndNoProhibitedInvestmentContent <;> decide

theorem art25_violation_negated_iff (investmentReturnExpectationAd riskWarningAndNoProhibitedInvestmentContent : FactStatus) :
    (art25InvestmentReturn.expected investmentReturnExpectationAd riskWarningAndNoProhibitedInvestmentContent).violated = .negated ↔
      investmentReturnExpectationAd = .negated ∨ riskWarningAndNoProhibitedInvestmentContent = .established := by
  cases investmentReturnExpectationAd <;> cases riskWarningAndNoProhibitedInvestmentContent <;> decide

theorem art25_violation_undetermined_iff (investmentReturnExpectationAd riskWarningAndNoProhibitedInvestmentContent : FactStatus) :
    (art25InvestmentReturn.expected investmentReturnExpectationAd riskWarningAndNoProhibitedInvestmentContent).violated = .undetermined ↔
      investmentReturnExpectationAd ≠ .negated ∧ riskWarningAndNoProhibitedInvestmentContent ≠ .established ∧
        (investmentReturnExpectationAd = .undetermined ∨ riskWarningAndNoProhibitedInvestmentContent = .undetermined) := by
  cases investmentReturnExpectationAd <;> cases riskWarningAndNoProhibitedInvestmentContent <;> decide

theorem art25_boundaries :
    (art25InvestmentReturn.expected .established .negated).violated = .established ∧
    (art25InvestmentReturn.expected .established .established).violated = .negated ∧
    (art25InvestmentReturn.expected .negated .negated).violated = .negated ∧
    (art25InvestmentReturn.expected .established .negated).dutyApplies = .established := by
  decide

theorem art25_unknown_boundaries :
    (art25InvestmentReturn.expected .established .undetermined).violated = .undetermined ∧
    (art25InvestmentReturn.expected .undetermined .negated).violated = .undetermined ∧
    (art25InvestmentReturn.expected .undetermined .established).violated = .negated ∧
    (art25InvestmentReturn.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第26条：房地产广告房源信息真实、面积表明建筑面积或者套内建筑面积并不得含有升值或者投资回报承诺等内容的义务与违反。 -/
@[legal_model] structure Art26RealEstateOutcome where
  /-- 房地产广告真实列明房源信息、标明面积并避免禁止内容的义务成立。 -/
  dutyApplies : FactStatus
  /-- 房地产广告未真实列明房源信息、未按规定标明面积或者含有禁止内容。 -/
  violated : FactStatus

@[legal_model] def art26RealEstate :
    LegalModel (FactStatus → FactStatus → Art26RealEstateOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 26, "1"⟩,
       "房地产广告，房源信息应当真实，面积应当表明为建筑面积或者套内建筑面积，并不得含有下列内容：（一）升值或者投资回报的承诺；（二）以项目到达某一具体参照物的所需时间表示项目位置；（三）违反国家有关价格管理的规定；（四）对规划或者建设中的交通、商业、文化教育设施以及其他市政条件作误导宣传。"⟩
     methods := [.literal]
     conclusion := "房地产广告（`realEstateAd`）时，房源信息真实、面积表明为建筑面积或者套内建筑面积，并且不含有升值或者投资回报承诺、以项目到达某一具体参照物的所需时间表示项目位置、违反国家有关价格管理规定、对规划或者建设中的交通、商业、文化教育设施以及其他市政条件作误导宣传内容的义务（`dutyApplies`）成立；义务成立而未真实列明房源信息、未按规定标明面积或者含有上述禁止内容（`truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent` 明确否定）时违反（`violated`）成立；义务成立而是否履行未定时未定。"
     scopeNote := "只核第26条房地产广告房源信息真实、面积表明为建筑面积或者套内建筑面积以及不得含有升值或者投资回报承诺、以时间表示项目位置、违反价格管理规定、对规划或者建设中的交通商业文化教育设施以及其他市政条件作误导宣传内容的义务。广告是否属于房地产广告、房源信息是否真实、面积是否按规定表明以及是否含有禁止内容作为外部事实提供；法律责任条款不在本模型展开。"
     externalFacts := [
       "广告为房地产广告",
       "房源信息真实，面积表明为建筑面积或者套内建筑面积，且不含有升值或者投资回报承诺、以项目到达某一具体参照物的所需时间表示项目位置、违反国家有关价格管理规定、对规划或者建设中的交通商业文化教育设施以及其他市政条件作误导宣传的内容"
     ] },
   fun realEstateAd truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent =>
     { dutyApplies := realEstateAd
       violated := realEstateAd.and truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent.not }⟩

theorem art26_duty_iff (realEstateAd truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent : FactStatus) :
    (art26RealEstate.expected realEstateAd truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent).dutyApplies = .established ↔
      realEstateAd = .established := by
  cases realEstateAd <;> cases truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent <;> decide

theorem art26_duty_negated_iff (realEstateAd truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent : FactStatus) :
    (art26RealEstate.expected realEstateAd truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent).dutyApplies = .negated ↔
      realEstateAd = .negated := by
  cases realEstateAd <;> cases truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent <;> decide

theorem art26_duty_undetermined_iff (realEstateAd truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent : FactStatus) :
    (art26RealEstate.expected realEstateAd truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent).dutyApplies = .undetermined ↔
      realEstateAd = .undetermined := by
  cases realEstateAd <;> cases truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent <;> decide

theorem art26_violation_iff (realEstateAd truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent : FactStatus) :
    (art26RealEstate.expected realEstateAd truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent).violated = .established ↔
      realEstateAd = .established ∧ truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent = .negated := by
  cases realEstateAd <;> cases truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent <;> decide

theorem art26_violation_negated_iff (realEstateAd truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent : FactStatus) :
    (art26RealEstate.expected realEstateAd truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent).violated = .negated ↔
      realEstateAd = .negated ∨ truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent = .established := by
  cases realEstateAd <;> cases truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent <;> decide

theorem art26_violation_undetermined_iff (realEstateAd truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent : FactStatus) :
    (art26RealEstate.expected realEstateAd truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent).violated = .undetermined ↔
      realEstateAd ≠ .negated ∧ truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent ≠ .established ∧
        (realEstateAd = .undetermined ∨ truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent = .undetermined) := by
  cases realEstateAd <;> cases truthfulListingAreaSpecifiedAndNoProhibitedRealEstateContent <;> decide

theorem art26_boundaries :
    (art26RealEstate.expected .established .negated).violated = .established ∧
    (art26RealEstate.expected .established .established).violated = .negated ∧
    (art26RealEstate.expected .negated .negated).violated = .negated ∧
    (art26RealEstate.expected .established .negated).dutyApplies = .established := by
  decide

theorem art26_unknown_boundaries :
    (art26RealEstate.expected .established .undetermined).violated = .undetermined ∧
    (art26RealEstate.expected .undetermined .negated).violated = .undetermined ∧
    (art26RealEstate.expected .undetermined .established).violated = .negated ∧
    (art26RealEstate.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第27条：农作物种子、林木种子、草种子、种畜禽、水产苗种和种养殖广告不得含有作科学上无法验证的断言等所列内容。 -/
@[legal_model] def art27SeedBreeding :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 27, "1"⟩,
       "农作物种子、林木种子、草种子、种畜禽、水产苗种和种养殖广告关于品种名称、生产性能、生长量或者产量、品质、抗性、特殊使用价值、经济价值、适宜种植或者养殖的范围和条件等方面的表述应当真实、清楚、明白，并不得含有下列内容：（一）作科学上无法验证的断言；（二）表示功效的断言或者保证；（三）对经济效益进行分析、预测或者作保证性承诺；（四）利用科研单位、学术机构、技术推广机构、行业协会或者专业人士、用户的名义或者形象作推荐、证明。"⟩
     methods := [.literal]
     conclusion := "农作物种子、林木种子、草种子、种畜禽、水产苗种和种养殖广告（`seedBreedingAd`）含有第27条所列内容之一（`containsArticle27ProhibitedContent`）均确认时，违反第27条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第27条农作物种子、林木种子、草种子、种畜禽、水产苗种和种养殖广告关于品种名称、生产性能、生长量或者产量、品质、抗性、特殊使用价值、经济价值、适宜种植或者养殖的范围和条件等表述真实、清楚、明白，并不得含有作科学上无法验证的断言、表示功效的断言或者保证、对经济效益进行分析预测或者作保证性承诺、利用科研单位等名义或者形象作推荐证明内容的禁止。广告类型与是否含有上述内容作为外部事实提供；法律责任条款不在本模型展开。"
     externalFacts := [
       "广告为农作物种子、林木种子、草种子、种畜禽、水产苗种或者种养殖广告",
       "广告含有作科学上无法验证的断言、表示功效的断言或者保证、对经济效益进行分析预测或者作保证性承诺、利用科研单位、学术机构、技术推广机构、行业协会或者专业人士、用户的名义或者形象作推荐证明的内容之一"
     ] },
   fun seedBreedingAd containsArticle27ProhibitedContent =>
     seedBreedingAd.and containsArticle27ProhibitedContent⟩

theorem art27_iff (seedBreedingAd containsArticle27ProhibitedContent : FactStatus) :
    art27SeedBreeding.expected seedBreedingAd containsArticle27ProhibitedContent = .established ↔
      seedBreedingAd = .established ∧ containsArticle27ProhibitedContent = .established := by
  cases seedBreedingAd <;> cases containsArticle27ProhibitedContent <;> decide

theorem art27_negated_iff (seedBreedingAd containsArticle27ProhibitedContent : FactStatus) :
    art27SeedBreeding.expected seedBreedingAd containsArticle27ProhibitedContent = .negated ↔
      seedBreedingAd = .negated ∨ containsArticle27ProhibitedContent = .negated := by
  cases seedBreedingAd <;> cases containsArticle27ProhibitedContent <;> decide

theorem art27_undetermined_iff (seedBreedingAd containsArticle27ProhibitedContent : FactStatus) :
    art27SeedBreeding.expected seedBreedingAd containsArticle27ProhibitedContent = .undetermined ↔
      seedBreedingAd ≠ .negated ∧ containsArticle27ProhibitedContent ≠ .negated ∧
        (seedBreedingAd = .undetermined ∨ containsArticle27ProhibitedContent = .undetermined) := by
  cases seedBreedingAd <;> cases containsArticle27ProhibitedContent <;> decide

theorem art27_boundaries :
    art27SeedBreeding.expected .established .established = .established ∧
    art27SeedBreeding.expected .established .negated = .negated ∧
    art27SeedBreeding.expected .negated .established = .negated ∧
    art27SeedBreeding.expected .negated .negated = .negated := by
  decide

theorem art27_unknown_boundaries :
    art27SeedBreeding.expected .established .undetermined = .undetermined ∧
    art27SeedBreeding.expected .undetermined .established = .undetermined ∧
    art27SeedBreeding.expected .negated .undetermined = .negated ∧
    art27SeedBreeding.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第33条：广告主或者广告经营者在广告中使用他人名义或者形象应当事先取得书面同意，涉及无民事行为能力人、限制民事行为能力人的应当取得其监护人书面同意的义务与违反。 -/
@[legal_model] structure Art33ConsentOutcome where
  /-- 广告中使用他人名义或者形象事先取得书面同意的义务成立。 -/
  dutyApplies : FactStatus
  /-- 在广告中使用他人名义或者形象而未事先取得本人或者监护人书面同意。 -/
  violated : FactStatus

@[legal_model] def art33UseOthersNameOrImage :
    LegalModel (FactStatus → FactStatus → Art33ConsentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 33, "1"⟩,
       "广告主或者广告经营者在广告中使用他人名义或者形象的，应当事先取得其书面同意；使用无民事行为能力人、限制民事行为能力人的名义或者形象的，应当事先取得其监护人的书面同意。"⟩
     methods := [.literal]
     conclusion := "广告主或者广告经营者在广告中使用他人名义或者形象（`usesOthersNameOrImageInAd`）时，事先取得其书面同意，使用无民事行为能力人、限制民事行为能力人的名义或者形象的已事先取得其监护人书面同意的义务（`dutyApplies`）成立；义务成立而未事先取得书面同意（`priorWrittenConsentObtained` 明确否定）时违反（`violated`）成立；义务成立而是否取得书面同意未定时未定。"
     scopeNote := "只核第33条在广告中使用他人名义或者形象事先取得书面同意、使用无民事行为能力人或者限制民事行为能力人的名义或者形象事先取得监护人书面同意的义务。使用他人名义或者形象的事实、是否事先取得本人或者监护人书面同意作为外部事实提供；广告代言人的其他义务、广告经营者与发布者的审查义务以及法律责任条款不在本模型展开。"
     externalFacts := [
       "广告主或者广告经营者在广告中使用他人名义或者形象",
       "事先取得本人书面同意，使用无民事行为能力人或者限制民事行为能力人的名义或者形象的已事先取得其监护人书面同意"
     ] },
   fun usesOthersNameOrImageInAd priorWrittenConsentObtained =>
     { dutyApplies := usesOthersNameOrImageInAd
       violated := usesOthersNameOrImageInAd.and priorWrittenConsentObtained.not }⟩

theorem art33_duty_iff (usesOthersNameOrImageInAd priorWrittenConsentObtained : FactStatus) :
    (art33UseOthersNameOrImage.expected usesOthersNameOrImageInAd priorWrittenConsentObtained).dutyApplies = .established ↔
      usesOthersNameOrImageInAd = .established := by
  cases usesOthersNameOrImageInAd <;> cases priorWrittenConsentObtained <;> decide

theorem art33_duty_negated_iff (usesOthersNameOrImageInAd priorWrittenConsentObtained : FactStatus) :
    (art33UseOthersNameOrImage.expected usesOthersNameOrImageInAd priorWrittenConsentObtained).dutyApplies = .negated ↔
      usesOthersNameOrImageInAd = .negated := by
  cases usesOthersNameOrImageInAd <;> cases priorWrittenConsentObtained <;> decide

theorem art33_duty_undetermined_iff (usesOthersNameOrImageInAd priorWrittenConsentObtained : FactStatus) :
    (art33UseOthersNameOrImage.expected usesOthersNameOrImageInAd priorWrittenConsentObtained).dutyApplies = .undetermined ↔
      usesOthersNameOrImageInAd = .undetermined := by
  cases usesOthersNameOrImageInAd <;> cases priorWrittenConsentObtained <;> decide

theorem art33_violation_iff (usesOthersNameOrImageInAd priorWrittenConsentObtained : FactStatus) :
    (art33UseOthersNameOrImage.expected usesOthersNameOrImageInAd priorWrittenConsentObtained).violated = .established ↔
      usesOthersNameOrImageInAd = .established ∧ priorWrittenConsentObtained = .negated := by
  cases usesOthersNameOrImageInAd <;> cases priorWrittenConsentObtained <;> decide

theorem art33_violation_negated_iff (usesOthersNameOrImageInAd priorWrittenConsentObtained : FactStatus) :
    (art33UseOthersNameOrImage.expected usesOthersNameOrImageInAd priorWrittenConsentObtained).violated = .negated ↔
      usesOthersNameOrImageInAd = .negated ∨ priorWrittenConsentObtained = .established := by
  cases usesOthersNameOrImageInAd <;> cases priorWrittenConsentObtained <;> decide

theorem art33_violation_undetermined_iff (usesOthersNameOrImageInAd priorWrittenConsentObtained : FactStatus) :
    (art33UseOthersNameOrImage.expected usesOthersNameOrImageInAd priorWrittenConsentObtained).violated = .undetermined ↔
      usesOthersNameOrImageInAd ≠ .negated ∧ priorWrittenConsentObtained ≠ .established ∧
        (usesOthersNameOrImageInAd = .undetermined ∨ priorWrittenConsentObtained = .undetermined) := by
  cases usesOthersNameOrImageInAd <;> cases priorWrittenConsentObtained <;> decide

theorem art33_boundaries :
    (art33UseOthersNameOrImage.expected .established .negated).violated = .established ∧
    (art33UseOthersNameOrImage.expected .established .established).violated = .negated ∧
    (art33UseOthersNameOrImage.expected .negated .negated).violated = .negated ∧
    (art33UseOthersNameOrImage.expected .established .negated).dutyApplies = .established := by
  decide

theorem art33_unknown_boundaries :
    (art33UseOthersNameOrImage.expected .established .undetermined).violated = .undetermined ∧
    (art33UseOthersNameOrImage.expected .undetermined .negated).violated = .undetermined ∧
    (art33UseOthersNameOrImage.expected .undetermined .established).violated = .negated ∧
    (art33UseOthersNameOrImage.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

end CnLaw.Semantics.Economic.Advertising.ContentStandards
