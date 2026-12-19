import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国涉外民事关系法律适用法 — 第一章一般规定（第1—10条）

2010-10-28 第十一届全国人大常委会第十七次会议通过（主席令第三十六号），
自 2011-04-01 起施行，全法 52 条；施行以来未修正，本区间条号无位移。

本专题为第一章「一般规定」第1—10条，共十条。官方全文经最高人民法院国际商事法庭
（cicc.court.gov.cn）、最高人民法院数字图书馆、沈阳市司法局、中国法院网、
广西壮族自治区政府门户网站五处逐字双向核对，与仓库固定镜像
CnLawNational.N.CivilCommercial.S022（施行日 2011-04-01，Layer-2 霍菲尔德规范层，
57 款 i_0—i_56）逐字一致；gov.cn 与 npc.gov.cn 旧正文链接本轮跳转首页，已回退上述
五源与镜像，人大网草案说明仅作沿革参考不作为现行引文。

本专题只核第1—10条：第1条立法目的与适用范围；第2条依本法确定、特别法优先与
最密切联系兜底；第3条当事人意思自治（可以明示选择）；第4条强制性规定直接适用；
第5条公共秩序保留；第6条区际法律冲突的最密切联系区域；第7条诉讼时效准据法；
第8条定性适用法院地法；第9条反致排除；第10条外国法查明三段规则。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第2条三层规则分列：依本法确定为基准；「其他法律另有特别规定」为特别法优先
   （established→特别规定适用，恒等映射，不静默取消特别法）；「本法和其他法律
   没有规定」为开放兜底，须两项「无规定」同时成立（合取 fail-closed）方触发
   最密切联系，任一项未定则保持未定，不臆断存在或不存在规定。「最密切联系」
   为开放概念，外部核定。
2. 第3条「可以明示选择」为裁量授权（许可），非羁束义务；「依照法律规定」为
   门控（依法方得选择），不静默编码为任何当事人均得任意选择；授权与义务分列。
3. 第4条「直接适用」为羁束义务，以「中国法有强制性规定」为必要条件
   （fail-closed），未核定存在强制性规定时保持未定，不臆断直接适用。
4. 第5条公共秩序保留以「外国法适用将损害社会公共利益」为触发，恒等映射；
   「社会公共利益」为开放概念，外部核定，不静默扩张保留范围。
5. 第6条区际法律冲突须「适用外国法」与「该国不同区域实施不同法律」两项
   合取（negated 主导，fail-closed）方触发最密切联系区域法律；主体与区域法律
   术语相对性限定本法本专题。
6. 第9条排除反致：「外国法律不包括该国的法律适用法」为排除规范，以
   「拟纳入该国法律适用法（反致）」成立为触发，恒等映射（established→排除成立），
   不用 .not 倒置，不静默允许反致。
7. 第10条三段分列：①法院/仲裁机构/行政机关查明义务（羁束义务，主体为法定列举，
   由案件性质外部核定，不建有限枚举规避检查）；②当事人选择外国法时「应当提供
   该国法律」（羁束义务，以选择成立为门控）；③「不能查明」或「该国法律没有
   规定」二择一 or（established 主导）→适用中国法，两项皆 negated 才不触发，
   任一 undetermined 保持未定。

术语相对性：「涉外民事关系」「最密切联系」「强制性规定」「社会公共利益」
「法院地法律」「外国法律」均限定涉外民事关系法律适用法第一章本专题命名空间，
不与民法、民事诉讼法等异义术语共享全局谓词。

三值语义一律复用 Organization.FactStatus 强克莱尼：
negated 主导 and、established 主导 or、not 保持 undetermined；
范围外返回未定（undetermined），不得编码为禁止或义务否定。
查明主体、强制性规定存在与否、公共利益损害、区域法律、准据法确定状态等
事实均由外部核定，模型不臆断。
-/

namespace CnLaw.Semantics.CivilCommercial.ForeignRelations.ChoiceOfLawGeneral
open CnLaw CnLaw.Organization

-- ============ 第1条 立法目的与适用范围 ============

@[legal_source] def srcArt1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 1, "1"⟩
  quotation := "为了明确涉外民事关系的法律适用，合理解决涉外民事争议，维护当事人的合法权益，制定本法。"

/-- 第1条：本法适用范围限于涉外民事关系的法律适用。输入为外部核定的「是否落入涉外民事关系法律适用」事实。 -/
@[legal_model] def lawScopeApplies : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt1
     methods := [.literal]
     conclusion := "为了明确涉外民事关系的法律适用、合理解决涉外民事争议、维护当事人合法权益，制定本法。"
     scopeNote := "立法目的条款，仅界定本法调整对象为涉外民事关系的法律适用；输入为是否落入该适用范围，恒等映射；不据此推出任何实体权利义务。"
     externalFacts := ["具体关系是否属于涉外民事关系及其法律适用问题"] },
   fun inScope => inScope⟩

theorem lawScopeApplies_identity (a : FactStatus) :
    lawScopeApplies.expected a = a := by rfl

theorem lawScopeApplies_established :
    lawScopeApplies.expected .established = .established := by decide

theorem lawScopeApplies_undetermined :
    lawScopeApplies.expected .undetermined = .undetermined := by decide

-- ============ 第2条 依本法确定、特别法优先与最密切联系兜底 ============

@[legal_source] def srcArt2p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 2, "1"⟩
  quotation := "涉外民事关系适用的法律，依照本法确定。"

@[legal_source] def srcArt2p1special : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 2, "1"⟩
  quotation := "其他法律对涉外民事关系法律适用另有特别规定的，依照其规定。"

@[legal_source] def srcArt2p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 2, "2"⟩
  quotation := "本法和其他法律对涉外民事关系法律适用没有规定的，适用与该涉外民事关系有最密切联系的法律。"

/-- 第2条第1款后段：其他法律有特别规定时依特别规定（特别法优先，恒等映射）。 -/
@[legal_model] def specialLawPrevails : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt2p1special
     methods := [.literal]
     conclusion := "其他法律对涉外民事关系法律适用另有特别规定的，依照其规定。"
     scopeNote := "输入为「其他法律是否另有特别规定」：established→特别规定适用成立（特别法优先）；negated→无特别规定，回到本法（srcArt2p1）；undetermined→保持未定。不静默取消特别法，也不臆断特别规定存在。"
     externalFacts := ["其他法律对该涉外民事关系法律适用是否有特别规定"] },
   fun hasSpecial => hasSpecial⟩

theorem specialLawPrevails_identity (a : FactStatus) :
    specialLawPrevails.expected a = a := by rfl

theorem specialLawPrevails_established :
    specialLawPrevails.expected .established = .established := by decide

theorem specialLawPrevails_undetermined :
    specialLawPrevails.expected .undetermined = .undetermined := by decide

/-- 第2条第2款：本法与其他法律均无规定时适用最密切联系法律（开放兜底，合取 fail-closed）。 -/
@[legal_model] def closestConnectionFallback : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt2p2
     methods := [.literal, .systematic]
     supporting := [⟨srcArt2p1special, .relatedProvision,
       "第2条第1款后段的特别规定优先与第2款兜底构成顺位：先依本法、有特别规定依特别规定，二者皆无规定方进入最密切联系兜底。"⟩]
     conclusion := "本法和其他法律对涉外民事关系法律适用没有规定的，适用与该涉外民事关系有最密切联系的法律。"
     scopeNote := "输入一为「本法无规定」、输入二为「其他法律无规定」，均须 established（确认无规定）方触发兜底（合取，negated 主导，fail-closed）；任一 negated（确有规定）则不触发兜底，任一 undetermined 保持未定。『最密切联系』为开放概念，外部核定。"
     assumptions := ["以 established 表示『确认无规定』；是否存在规定由有权机关外部核定。"]
     externalFacts := ["本法对该关系是否有规定", "其他法律对该关系是否有规定", "与关系有最密切联系的法律为何"] },
   fun noInThisLaw noInOtherLaw => noInThisLaw.and noInOtherLaw⟩

theorem closestConnectionFallback_established_iff (a b : FactStatus) :
    closestConnectionFallback.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem closestConnectionFallback_fail_closed (a b : FactStatus) :
    closestConnectionFallback.expected .negated b = .negated ∧
      closestConnectionFallback.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

theorem closestConnectionFallback_undetermined :
    closestConnectionFallback.expected .established .undetermined = .undetermined := by decide

-- ============ 第3条 当事人意思自治（可以明示选择） ============

@[legal_source] def srcArt3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 3, "1"⟩
  quotation := "当事人依照法律规定可以明示选择涉外民事关系适用的法律。"

/-- 第3条：当事人依法可以明示选择适用法律（裁量授权，非羁束义务）。 -/
@[legal_model] def partyAutonomyPermission : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt3
     methods := [.literal]
     conclusion := "当事人依照法律规定可以明示选择涉外民事关系适用的法律。"
     scopeNote := "输入为「当事人是否已依法明示选择」：established→选择成立；negated→未依法选择则不成立；undetermined→保持未定。『可以』为授权许可非羁束义务，『依照法律规定』为门控（依法方得选择），不编码为任何当事人均得任意选择，不与义务混同。"
     externalFacts := ["当事人是否依法作出明示选择", "所选法律是否为法律所允许"] },
   fun lawfullyChosen => lawfullyChosen⟩

theorem partyAutonomyPermission_identity (a : FactStatus) :
    partyAutonomyPermission.expected a = a := by rfl

theorem partyAutonomyPermission_is_permission_not_duty :
    partyAutonomyPermission.expected .undetermined = .undetermined := by decide

theorem partyAutonomyPermission_established :
    partyAutonomyPermission.expected .established = .established := by decide

-- ============ 第4条 强制性规定直接适用 ============

@[legal_source] def srcArt4 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 4, "1"⟩
  quotation := "中华人民共和国法律对涉外民事关系有强制性规定的，直接适用该强制性规定。"

/-- 第4条：中国法有强制性规定时直接适用（羁束义务，必要条件 fail-closed）。 -/
@[legal_model] def mandatoryRuleDirectApply : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt4
     methods := [.literal]
     conclusion := "中华人民共和国法律对涉外民事关系有强制性规定的，直接适用该强制性规定。"
     scopeNote := "输入为「中国法是否有强制性规定」：established→直接适用义务成立；negated→无强制性规定则不触发；undetermined→未核定存在与否时保持未定，不臆断直接适用。『直接适用』为羁束义务，排除当事人选择与其他冲突规则。"
     externalFacts := ["中华人民共和国法律对该涉外民事关系是否有强制性规定"] },
   fun hasMandatory => hasMandatory⟩

theorem mandatoryRuleDirectApply_identity (a : FactStatus) :
    mandatoryRuleDirectApply.expected a = a := by rfl

theorem mandatoryRuleDirectApply_established :
    mandatoryRuleDirectApply.expected .established = .established := by decide

theorem mandatoryRuleDirectApply_undetermined :
    mandatoryRuleDirectApply.expected .undetermined = .undetermined := by decide

-- ============ 第5条 公共秩序保留 ============

@[legal_source] def srcArt5 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 5, "1"⟩
  quotation := "外国法律的适用将损害中华人民共和国社会公共利益的，适用中华人民共和国法律。"

/-- 第5条：外国法适用将损害社会公共利益时适用中国法（公共秩序保留，恒等映射）。 -/
@[legal_model] def publicOrderReservation : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt5
     methods := [.literal]
     conclusion := "外国法律的适用将损害中华人民共和国社会公共利益的，适用中华人民共和国法律。"
     scopeNote := "输入为「外国法适用是否将损害社会公共利益」：established→适用中国法成立；negated→不损害则不触发保留；undetermined→保持未定。『社会公共利益』为开放概念，外部核定，不静默扩张保留范围；不因保留触发即否定外国法一切效力。"
     externalFacts := ["外国法适用是否将损害中华人民共和国社会公共利益"] },
   fun harmsPublic => harmsPublic⟩

theorem publicOrderReservation_identity (a : FactStatus) :
    publicOrderReservation.expected a = a := by rfl

theorem publicOrderReservation_established :
    publicOrderReservation.expected .established = .established := by decide

theorem publicOrderReservation_undetermined :
    publicOrderReservation.expected .undetermined = .undetermined := by decide

-- ============ 第6条 区际法律冲突 ============

@[legal_source] def srcArt6 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 6, "1"⟩
  quotation := "涉外民事关系适用外国法律，该国不同区域实施不同法律的，适用与该涉外民事关系有最密切联系区域的法律。"

/-- 第6条：适用外国法且该国不同区域实施不同法律时适用最密切联系区域法律（合取 fail-closed）。 -/
@[legal_model] def regionalConflictFallback : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt6
     methods := [.literal, .systematic]
     conclusion := "涉外民事关系适用外国法律、该国不同区域实施不同法律的，适用与该涉外民事关系有最密切联系区域的法律。"
     scopeNote := "输入一为「适用外国法」、输入二为「该国不同区域实施不同法律」，两项合取（negated 主导，fail-closed）；任一 negated 则不触发区际指定，任一 undetermined 保持未定。『最密切联系区域』外部核定；术语相对性：本条『区域』限指外国内的不同法律区域。"
     assumptions := ["输入的『适用外国法』状态已依第2—5条先行核定。"]
     externalFacts := ["该涉外民事关系是否适用外国法", "该外国不同区域是否实施不同法律", "与该关系有最密切联系的区域及其法律"] },
   fun applyForeign multiRegion => applyForeign.and multiRegion⟩

theorem regionalConflictFallback_established_iff (a b : FactStatus) :
    regionalConflictFallback.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem regionalConflictFallback_fail_closed (a b : FactStatus) :
    regionalConflictFallback.expected .negated b = .negated ∧
      regionalConflictFallback.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

theorem regionalConflictFallback_undetermined :
    regionalConflictFallback.expected .established .undetermined = .undetermined := by decide

-- ============ 第7条 诉讼时效准据法 ============

@[legal_source] def srcArt7 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 7, "1"⟩
  quotation := "诉讼时效，适用相关涉外民事关系应当适用的法律。"

/-- 第7条：诉讼时效适用相关涉外民事关系应适用的法律（转致，随主关系准据法）。 -/
@[legal_model] def limitationLawFollows : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt7
     methods := [.literal, .systematic]
     conclusion := "诉讼时效，适用相关涉外民事关系应当适用的法律。"
     scopeNote := "输入为「相关涉外民事关系应适用的法律是否已依法确定」：established→时效准据法随之确定；undetermined→主关系准据法未定时保持未定；不独立为时效选择另一法律，不静默固定为法院地法。"
     externalFacts := ["相关涉外民事关系应适用的法律是否已依法确定"] },
   fun governingDetermined => governingDetermined⟩

theorem limitationLawFollows_identity (a : FactStatus) :
    limitationLawFollows.expected a = a := by rfl

theorem limitationLawFollows_established :
    limitationLawFollows.expected .established = .established := by decide

theorem limitationLawFollows_undetermined :
    limitationLawFollows.expected .undetermined = .undetermined := by decide

-- ============ 第8条 定性适用法院地法 ============

@[legal_source] def srcArt8 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 8, "1"⟩
  quotation := "涉外民事关系的定性，适用法院地法律。"

/-- 第8条：涉外民事关系的定性适用法院地法（恒等映射）。 -/
@[legal_model] def characterizationByForumLaw : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt8
     methods := [.literal]
     conclusion := "涉外民事关系的定性，适用法院地法律。"
     scopeNote := "输入为「法院地法已确定且据以定性」状态：established→定性适用法院地法成立；undetermined→法院地法或定性结论未定时保持未定。术语相对性：『定性』在本专题指涉外民事关系的识别，不与民事实体法定性共享全局谓词。"
     externalFacts := ["法院地法律为何", "是否已据法院地法完成定性"] },
   fun forumDetermined => forumDetermined⟩

theorem characterizationByForumLaw_identity (a : FactStatus) :
    characterizationByForumLaw.expected a = a := by rfl

theorem characterizationByForumLaw_established :
    characterizationByForumLaw.expected .established = .established := by decide

theorem characterizationByForumLaw_undetermined :
    characterizationByForumLaw.expected .undetermined = .undetermined := by decide

-- ============ 第9条 反致排除 ============

@[legal_source] def srcArt9 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 9, "1"⟩
  quotation := "涉外民事关系适用的外国法律，不包括该国的法律适用法。"

/-- 第9条：外国法律不包括该国法律适用法（排除反致，恒等映射不倒置）。 -/
@[legal_model] def renvoiExcluded : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt9
     methods := [.literal]
     conclusion := "涉外民事关系适用的外国法律，不包括该国的法律适用法。"
     scopeNote := "排除规范：输入为「拟纳入该国法律适用法（反致）」事实，established→排除成立（established）；negated→无反致主张则排除规则不触发；undetermined→保持未定。不用 .not 倒置，避免『无反致反而排除成立』的语义倒置；不静默允许反致。"
     externalFacts := ["是否主张适用外国的法律适用法（反致）"] },
   fun renvoiClaimed => renvoiClaimed⟩

theorem renvoiExcluded_identity (a : FactStatus) :
    renvoiExcluded.expected a = a := by rfl

theorem renvoiExcluded_renvoi_triggers :
    renvoiExcluded.expected .established = .established := by decide

theorem renvoiExcluded_undetermined :
    renvoiExcluded.expected .undetermined = .undetermined := by decide

-- ============ 第10条 外国法查明三段规则 ============

@[legal_source] def srcArt10p1court : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 10, "1"⟩
  quotation := "涉外民事关系适用的外国法律，由人民法院、仲裁机构或者行政机关查明。"

@[legal_source] def srcArt10p1party : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 10, "1"⟩
  quotation := "当事人选择适用外国法律的，应当提供该国法律。"

@[legal_source] def srcArt10p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 10, "2"⟩
  quotation := "不能查明外国法律或者该国法律没有规定的，适用中华人民共和国法律。"

/-- 第10条第1款前段：外国法由法院/仲裁机构/行政机关查明（羁束义务）。 -/
@[legal_model] def foreignLawAscertainmentDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt10p1court
     methods := [.literal]
     conclusion := "涉外民事关系适用的外国法律，由人民法院、仲裁机构或者行政机关查明。"
     scopeNote := "输入为「需查明的外国法是否已依法查明」状态：established→查明义务成立；undetermined→未核定保持未定。查明主体为法定列举（法院/仲裁机构/行政机关），由案件性质外部核定具体主体，不建有限枚举规避检查；本模型只表达羁束义务是否成立，不判断查明结果。"
     externalFacts := ["具体由哪一法定主体查明", "外国法是否已依法查明"] },
   fun ascertained => ascertained⟩

theorem foreignLawAscertainmentDuty_identity (a : FactStatus) :
    foreignLawAscertainmentDuty.expected a = a := by rfl

theorem foreignLawAscertainmentDuty_established :
    foreignLawAscertainmentDuty.expected .established = .established := by decide

theorem foreignLawAscertainmentDuty_undetermined :
    foreignLawAscertainmentDuty.expected .undetermined = .undetermined := by decide

/-- 第10条第1款后段：当事人选择适用外国法时应当提供该国法律（羁束义务，选择门控）。 -/
@[legal_model] def partyProvideDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt10p1party
     methods := [.literal]
     conclusion := "当事人选择适用外国法律的，应当提供该国法律。"
     scopeNote := "输入为「当事人是否选择适用外国法」：established→提供义务成立；negated→未选择则不触发该义务；undetermined→保持未定。『应当』为羁束义务非裁量授权，以选择成立为必要条件（fail-closed）；与机关查明义务分列，主体相对性。"
     externalFacts := ["当事人是否选择适用外国法律"] },
   fun partyChose => partyChose⟩

theorem partyProvideDuty_identity (a : FactStatus) :
    partyProvideDuty.expected a = a := by rfl

theorem partyProvideDuty_established :
    partyProvideDuty.expected .established = .established := by decide

theorem partyProvideDuty_undetermined :
    partyProvideDuty.expected .undetermined = .undetermined := by decide

/-- 第10条第2款：不能查明或该国法无规定时适用中国法（二择一 or，established 主导）。 -/
@[legal_model] def chineseLawFallback : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt10p2
     methods := [.literal, .systematic]
     conclusion := "不能查明外国法律或者该国法律没有规定的，适用中华人民共和国法律。"
     scopeNote := "输入一为「不能查明外国法」、输入二为「该国法律没有规定」，二择一 or（established 主导）：任一 established→适用中国法成立；两项皆 negated→不触发；任一 undetermined 且另一非 established→保持未定。不把任一条件臆断为已核定，也不静默排除另一路径。"
     externalFacts := ["外国法是否不能查明", "该国法律是否对该事项没有规定"] },
   fun cannotAscertain noProvision => cannotAscertain.or noProvision⟩

theorem chineseLawFallback_established_iff (a b : FactStatus) :
    chineseLawFallback.expected a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem chineseLawFallback_both_negated :
    chineseLawFallback.expected .negated .negated = .negated := by decide

theorem chineseLawFallback_undetermined :
    chineseLawFallback.expected .undetermined .negated = .undetermined := by decide

end CnLaw.Semantics.CivilCommercial.ForeignRelations.ChoiceOfLawGeneral
