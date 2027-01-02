import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Criminal.GeneralProvisions.InsultAndDefamationCrime
import CnLaw.Semantics.Criminal.GeneralProvisions.FraudAndExtortion
import CnLaw.Semantics.Criminal.GeneralProvisions.FalseAccusationCrime

/-!
# 利用信息网络实施诽谤等刑事案件司法解释与网络暴力指导意见核验模型

主法源与配套规范（全部引文与公布原文逐字一致）：
1. 《最高人民法院、最高人民检察院关于办理利用信息网络实施诽谤等刑事案件适用法律若干问题的解释》
   （`法释〔2013〕21号`，2013年9月10日起施行，待登记标识 `fashi_2013_21`，第1条至第10条全文）；
2. 《最高人民法院、最高人民检察院、公安部关于依法惩治网络暴力违法犯罪的指导意见》
   （`法发〔2023〕14号`，2023年9月20日公布施行，待登记标识 `fafa_2023_14`，第8、10、12、13条核心可计算规则）。

跨模块桥接的主干模块：
- `CnLaw.Semantics.Criminal.GeneralProvisions.InsultAndDefamationCrime`（《刑法》第246条侮辱罪、诽谤罪及告诉才处理规则）
- `CnLaw.Semantics.Criminal.GeneralProvisions.FraudAndExtortion`（《刑法》第274条敲诈勒索罪及《法释〔2013〕10号》第6条出罪与从宽规则）
- `CnLaw.Semantics.Criminal.GeneralProvisions.FalseAccusationCrime`（《刑法》第243条诬告陷害罪及第3款错告、检举失实排除规则）

阅读与核验导航：
1. **信息网络范围、三类诽谤行为认定与合法检举/批评出罪边界**（《法释〔2013〕21号》第1、10条；《法发〔2023〕14号》第10条）：
   对比“捏造散布/篡改散布”与“明知是捏造事实而散布（须附加情节恶劣）”的要件差异，并核验合法网络检举揭发及正常批评对诽谤入罪的严格阻断。
2. **“情节严重”四项标准、零传播行政再犯与一年内累计计算**（《法释〔2013〕21号》第2、4条）：
   刻画点击浏览 `≥ 5000` 次、转发 `≥ 500` 次精确临界与单调性，二年内曾因诽谤受过行政处罚又诽谤时的零传播触发结构，以及一年内多次未经处理累计计算。
3. **自诉转公诉标准与程序分流**（《法释〔2013〕21号》第3条；《法发〔2023〕14号》第12、13条）：
   覆盖“严重危害社会秩序和国家利益”七项司法解释情形与五项指导意见情形，并桥接 `art246ComplaintRequired` 核验告诉才处理例外阻断与公诉/自诉分流。
4. **寻衅滋事转罪、发帖/删帖威胁敲诈桥接与有偿删帖/虚假发布非法经营阶梯**（《法释〔2013〕21号》第5、6、7、8、9条）：
   直连 `art274ExtortionSentencing` 与 `extortionVictimFaultNonCrimeAndLeniency` 核验第6条敲诈转化与被害人过错出罪联动；
   以人民币整数“分”精确刻画第7条个人（5万/2万，5倍25万/10万）与单位（15万/5万，5倍75万/25万）两档门槛、±1分临界与 `1:3` 对 `2:5` 非对称比例边界；
   刻画第8条共犯帮助与第9条竞合从一重处断。
5. **网络暴力五项法定从重处罚情形**（《法发〔2023〕14号》第8条）：
   完整覆盖针对未成年人/残疾人、水军打手、编造“涉性”话题、深度合成生成式人工智能及网络服务提供者发起组织五类情形。

模型边界：所有金额统一采用人民币整数“分”（`1 元 = 100 分`），点击浏览与转发次数为自然数；时间窗口（一年内、二年内）由外部结合具体案发与处罚日期核定，不作固定天数近似；未决事实统一以强克莱尼三值逻辑 `FactStatus` 保留，不塌陷为否定或肯定。本模块只忠实刻画现行规范文本的逻辑结构与精确算术边界，不将立法裁量或有意分级夸大为漏洞。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.NetworkDefamationAndCyberViolence

open CnLaw CnLaw.Organization CnLaw.LawSource
open CnLaw.Semantics.CriminalInsultDefamation
open CnLaw.Semantics.Criminal.GeneralProvisions.FraudAndExtortion
open CnLaw.Semantics.CriminalFalseAccusation

/-! ## 零、法源定位与三值逻辑基础辅助 -/

@[legal_auxiliary "构建《法释〔2013〕21号》待登记法源定位"]
private def fashi2013_21Provision (art : ArticleId) (para : String) : Provision :=
  ⟨.pending "fashi_2013_21"
      "最高人民法院、最高人民检察院关于办理利用信息网络实施诽谤等刑事案件适用法律若干问题的解释",
    "2013-09-10", art, para⟩

@[legal_auxiliary "构建《法发〔2023〕14号》待登记法源定位"]
private def fafa2023_14Provision (art : ArticleId) (para : String) : Provision :=
  ⟨.pending "fafa_2023_14"
      "最高人民法院、最高人民检察院、公安部关于依法惩治网络暴力违法犯罪的指导意见",
    "2023-09-20", art, para⟩

@[legal_auxiliary "三值自然数下界判断，无浮点与整除误差"]
private def geStatus (threshold value : Nat) : FactStatus :=
  FactStatus.ofBool (decide (threshold ≤ value))

@[legal_auxiliary "三值合取确证充要展开"]
private theorem and_est_iff (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取否定充要展开"]
private theorem and_neg_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取确证充要展开"]
private theorem or_est_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取否定充要展开"]
private theorem or_neg_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定确证充要展开"]
private theorem not_est_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值否定为假充要展开"]
private theorem not_neg_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "自然数下界判断确证充要展开"]
private theorem geStatus_est_iff (threshold value : Nat) :
    geStatus threshold value = .established ↔ threshold ≤ value := by
  unfold geStatus
  simp [FactStatus.ofBool_eq_established_iff]

@[legal_auxiliary "自然数下界判断否定充要展开"]
private theorem geStatus_neg_iff (threshold value : Nat) :
    geStatus threshold value = .negated ↔ value < threshold := by
  unfold geStatus
  simp [FactStatus.ofBool_eq_negated_iff]

/-! ## 一、信息网络范围、三类诽谤行为认定与合法检举/批评出罪（第1、10条；指导意见第10条） -/

/-- 《法释〔2013〕21号》第10条列举的五类信息网络。 -/
@[legal_model, legal_non_action] inductive InformationNetworkKind where
  | internet
  | broadcastTvNetwork
  | fixedCommNetwork
  | mobileCommNetwork
  | openPublicLan
  deriving DecidableEq, Repr

@[legal_model] def informationNetworkKinds : LegalModel (List InformationNetworkKind) :=
  ⟨{ source := ⟨fashi2013_21Provision 10 "1",
        "本解释所称信息网络，包括以计算机、电视机、固定电话机、移动电话机等电子设备为终端的计算机互联网、广播电视网、固定通信网、移动通信网等信息网络，以及向公众开放的局域网络。"⟩
     methods := [.literal]
     conclusion := "第10条列明五类信息网络载体，涵盖互联网、广播电视网、固定通信网、移动通信网及向公众开放的局域网络。"
     scopeNote := "条文使用“包括”属开放列举，未明列的新型同类网络需另行结合技术特征认定。" },
   [.internet, .broadcastTvNetwork, .fixedCommNetwork, .mobileCommNetwork, .openPublicLan]⟩

@[legal_model] def informationNetworkKindTerms :
    LegalModel.EnumerationMapping informationNetworkKinds where
  entries := [
    ("计算机互联网", [.internet]),
    ("广播电视网", [.broadcastTvNetwork]),
    ("固定通信网", [.fixedCommNetwork]),
    ("移动通信网", [.mobileCommNetwork]),
    ("向公众开放的局域网络", [.openPublicLan])]

theorem information_network_provision_article :
    informationNetworkKinds.reading.source.provision.article = .ordinary 10 := rfl

/-- 《法释〔2013〕21号》第1条三类“捏造事实诽谤他人”事实输入。 -/
@[legal_model] structure OnlineDefamationActFacts where
  /-- 第1条第1款第（一）项：捏造损害他人名誉的事实并在信息网络上散布或组织指使散布。 -/
  fabricatesAndDisseminates : FactStatus
  /-- 第1条第1款第（二）项：篡改原始信息内容为损害他人名誉的事实并在信息网络上散布或组织指使散布。 -/
  tampersOriginalAndDisseminates : FactStatus
  /-- 第1条第2款：明知是捏造的损害他人名誉的事实而在信息网络上散布。 -/
  knowinglyDisseminatesFabricated : FactStatus
  /-- 第1条第2款附加要件：情节恶劣。 -/
  egregiousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 《法释〔2013〕21号》第1条：三类行为成立“捏造事实诽谤他人”。
第1款两项直接成立；第2款“明知散布”须同时满足“情节恶劣”。 -/
@[legal_model] def art1FabricatedDefamationAct :
    LegalModel (OnlineDefamationActFacts → FactStatus) :=
  ⟨{ source := ⟨fashi2013_21Provision 1 "1",
        "具有下列情形之一的，应当认定为刑法第二百四十六条第一款规定的“捏造事实诽谤他人”：（一）捏造损害他人名誉的事实，在信息网络上散布，或者组织、指使人员在信息网络上散布的；（二）将信息网络上涉及他人的原始信息内容篡改为损害他人名誉的事实，在信息网络上散布，或者组织、指使人员在信息网络上散布的；"⟩
     supporting := [
       ⟨⟨fashi2013_21Provision 1 "2",
         "明知是捏造的损害他人名誉的事实，在信息网络上散布，情节恶劣的，以“捏造事实诽谤他人”论。"⟩,
        .relatedProvision, "第1条第2款对明知散布额外设置“情节恶劣”门槛。"⟩]
     methods := [.literal, .systematic]
     conclusion := "捏造或篡改原始信息并散布直接认定为“捏造事实诽谤他人”；仅明知是捏造事实而散布的，须同时达到“情节恶劣”方以“捏造事实诽谤他人”论。"
     scopeNote := "仅核行为要件认定，是否“损害他人名誉”及“情节恶劣”由外部事实核定。"
     externalFacts := ["是否捏造或篡改并散布损害他人名誉的事实，是否明知系捏造事实而散布，是否情节恶劣。"] },
   fun f =>
     (f.fabricatesAndDisseminates.or f.tampersOriginalAndDisseminates).or
       (f.knowinglyDisseminatesFabricated.and f.egregiousCircumstances)⟩

theorem art1_fabricated_defamation_est_iff (f : OnlineDefamationActFacts) :
    art1FabricatedDefamationAct.expected f = .established ↔
      f.fabricatesAndDisseminates = .established ∨
      f.tampersOriginalAndDisseminates = .established ∨
      (f.knowinglyDisseminatesFabricated = .established ∧ f.egregiousCircumstances = .established) := by
  unfold art1FabricatedDefamationAct
  simp only [or_est_iff, and_est_iff, or_assoc]

theorem art1_fabricated_defamation_neg_iff (f : OnlineDefamationActFacts) :
    art1FabricatedDefamationAct.expected f = .negated ↔
      f.fabricatesAndDisseminates = .negated ∧
      f.tampersOriginalAndDisseminates = .negated ∧
      (f.knowinglyDisseminatesFabricated = .negated ∨ f.egregiousCircumstances = .negated) := by
  unfold art1FabricatedDefamationAct
  simp only [or_neg_iff, and_neg_iff, and_assoc]

theorem art1_knowing_spread_requires_egregious_witness :
    art1FabricatedDefamationAct.expected ⟨.negated, .negated, .established, .negated⟩ = .negated ∧
    art1FabricatedDefamationAct.expected ⟨.negated, .negated, .established, .established⟩ = .established ∧
    art1FabricatedDefamationAct.expected ⟨.negated, .negated, .established, .undetermined⟩ = .undetermined := by
  decide

theorem art1_provision_article :
    art1FabricatedDefamationAct.reading.source.provision.article = .ordinary 1 := rfl

/-- 《法发〔2023〕14号》第10条：网络检举揭发与正当评论批评出罪事实输入。 -/
@[legal_model] structure LawfulReportOrCriticismFacts where
  /-- 通过信息网络检举、揭发他人犯罪或者违法违纪行为。 -/
  isOnlineTipOffOrReport : FactStatus
  /-- 故意捏造事实。 -/
  intentionallyFabricated : FactStatus
  /-- 明知是捏造的事实而故意散布。 -/
  knowinglySpreadFabricated : FactStatus
  /-- 针对他人言行发表评论、提出批评（含观点偏颇或言论偏激）。 -/
  isCommentOrCriticism : FactStatus
  /-- 肆意谩骂、恶意诋毁。 -/
  wantonAbuseOrMaliciousDisparagement : FactStatus
  deriving DecidableEq, Repr

/-- 《法发〔2023〕14号》第10条双出罪安全港：
第一分量核验网络检举揭发是否阻断诽谤认定；第二分量核验正常批评评论是否阻断侮辱认定。 -/
@[legal_model] def guidanceArt10SafeHarbors :
    LegalModel (LawfulReportOrCriticismFacts → FactStatus × FactStatus) :=
  ⟨{ source := ⟨fafa2023_14Provision 10 "1",
        "通过信息网络检举、揭发他人犯罪或者违法违纪行为，只要不是故意捏造事实或者明知是捏造的事实而故意散布的，不应当认定为诽谤违法犯罪。针对他人言行发表评论、提出批评，即使观点有所偏颇、言论有些偏激，只要不是肆意谩骂、恶意诋毁的，不应当认定为侮辱违法犯罪。"⟩
     methods := [.literal, .systematic]
     conclusion := "非故意捏造且非明知捏造故意散布的网络检举揭发阻断诽谤违法犯罪；非肆意谩骂且非恶意诋毁的批评评论阻断侮辱违法犯罪。"
     scopeNote := "第一分量对应检举揭发阻断诽谤；第二分量对应批评评论阻断侮辱。两分量相互独立，证据未决时保持未定、不直接归入阻断或入罪。"
     externalFacts := ["是否属检举揭发或批评评论，是否存在故意捏造、明知捏造故意散布或肆意谩骂恶意诋毁。"] },
   fun f =>
     (f.isOnlineTipOffOrReport.and (f.intentionallyFabricated.not.and f.knowinglySpreadFabricated.not),
      f.isCommentOrCriticism.and f.wantonAbuseOrMaliciousDisparagement.not)⟩

theorem guidance_art10_report_harbor_est_iff (f : LawfulReportOrCriticismFacts) :
    (guidanceArt10SafeHarbors.expected f).1 = .established ↔
      f.isOnlineTipOffOrReport = .established ∧
      f.intentionallyFabricated = .negated ∧
      f.knowinglySpreadFabricated = .negated := by
  unfold guidanceArt10SafeHarbors
  simp only [and_est_iff, not_est_iff]

theorem guidance_art10_report_harbor_neg_iff (f : LawfulReportOrCriticismFacts) :
    (guidanceArt10SafeHarbors.expected f).1 = .negated ↔
      f.isOnlineTipOffOrReport = .negated ∨
      f.intentionallyFabricated = .established ∨
      f.knowinglySpreadFabricated = .established := by
  unfold guidanceArt10SafeHarbors
  simp only [and_neg_iff, not_neg_iff]

theorem guidance_art10_criticism_harbor_est_iff (f : LawfulReportOrCriticismFacts) :
    (guidanceArt10SafeHarbors.expected f).2 = .established ↔
      f.isCommentOrCriticism = .established ∧
      f.wantonAbuseOrMaliciousDisparagement = .negated := by
  unfold guidanceArt10SafeHarbors
  simp only [and_est_iff, not_est_iff]

theorem guidance_art10_criticism_harbor_neg_iff (f : LawfulReportOrCriticismFacts) :
    (guidanceArt10SafeHarbors.expected f).2 = .negated ↔
      f.isCommentOrCriticism = .negated ∨
      f.wantonAbuseOrMaliciousDisparagement = .established := by
  unfold guidanceArt10SafeHarbors
  simp only [and_neg_iff, not_neg_iff]

theorem guidance_art10_components_distinct_and_undetermined_witness :
    guidanceArt10SafeHarbors.expected ⟨.established, .negated, .negated, .negated, .established⟩ =
      (.established, .negated) ∧
    guidanceArt10SafeHarbors.expected ⟨.established, .negated, .undetermined, .established, .negated⟩ =
      (.undetermined, .established) := by
  decide

theorem guidance_art10_provision_article :
    guidanceArt10SafeHarbors.reading.source.provision.article = .ordinary 10 := rfl

/-- 桥接《法发〔2023〕14号》第10条与《刑法》第246条/第243条第3款：
当网络检举揭发安全港确立时，第246条诽谤罪与第243条诬告陷害罪均不得成立（独立体现非有意捏造之出罪一致性）。 -/
@[legal_model] def bridgeLawfulReportBlocksDefamationAndFalseAccusation :
    LegalModel (LawfulReportOrCriticismFacts → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨fafa2023_14Provision 10 "1",
        "通过信息网络检举、揭发他人犯罪或者违法违纪行为，只要不是故意捏造事实或者明知是捏造的事实而故意散布的，不应当认定为诽谤违法犯罪。"⟩
     supporting := [
       ⟨art246InsultOrDefamationElements.reading.source, .relatedProvision, "《刑法》第246条第1款诽谤罪构成要件。"⟩,
       ⟨art243ExclusionApplies.reading.source, .relatedProvision, "《刑法》第243条第3款非有意诬陷之错告或者检举失实排除。"⟩]
     methods := [.systematic]
     conclusion := "检举揭发安全港确立时，同步阻断第246条诽谤罪与第243条诬告陷害罪（返回均否定）；安全港未确立且待核时保留原罪构成状态或未决。"
     scopeNote := "第一分量接驳第246条诽谤路径，第二分量接驳第243条诬告排除路径；参数依次为安全港事实、第246条情节严重状态、第243条意图使他人受刑责状态。" },
   fun f serious246 intends243 =>
     let harbor := (guidanceArt10SafeHarbors.expected f).1
     let defam246 := art246InsultOrDefamationElements.expected ⟨.negated, harbor.not, serious246⟩
     let falseAcc243 := art243FalseAccusationElements.expected ⟨f.intentionallyFabricated, intends243, serious246⟩
     (defam246, falseAcc243)⟩

theorem bridge_lawful_report_blocks_both_crimes (f : LawfulReportOrCriticismFacts)
    (serious246 intends243 : FactStatus)
    (h : (guidanceArt10SafeHarbors.expected f).1 = .established) :
    bridgeLawfulReportBlocksDefamationAndFalseAccusation.expected f serious246 intends243 =
      (.negated, .negated) := by
  have hf := (guidance_art10_report_harbor_est_iff f).mp h
  unfold bridgeLawfulReportBlocksDefamationAndFalseAccusation
  simp only [h, hf.2.1, art246InsultOrDefamationElements, art243FalseAccusationElements]
  cases serious246 <;> cases intends243 <;> decide

theorem bridge_lawful_report_exact_slot_and_article (f : LawfulReportOrCriticismFacts)
    (serious246 intends243 : FactStatus) :
    bridgeLawfulReportBlocksDefamationAndFalseAccusation.reading.source.provision.article = .ordinary 10 ∧
    bridgeLawfulReportBlocksDefamationAndFalseAccusation.expected f serious246 intends243 =
      (art246InsultOrDefamationElements.expected
          ⟨.negated, (guidanceArt10SafeHarbors.expected f).1.not, serious246⟩,
       art243FalseAccusationElements.expected
          ⟨f.intentionallyFabricated, intends243, serious246⟩) :=
  ⟨rfl, rfl⟩

/-! ## 二、“情节严重”四项标准、零传播行政再犯与一年内累计计算（第2、4条） -/

/-- 《法释〔2013〕21号》第2条四项“情节严重”事实输入。 -/
@[legal_model] structure Art2SeriousDefamationFacts where
  /-- 同一诽谤信息实际被点击、浏览次数。 -/
  clickOrViewCount : Nat
  /-- 同一诽谤信息被转发次数。 -/
  repostCount : Nat
  /-- 造成被害人或者其近亲属精神失常、自残、自杀等严重后果。 -/
  severeMentalOrSelfHarm : FactStatus
  /-- 二年内曾因诽谤受过行政处罚，又诽谤他人（时间窗口由外部据日期核定）。 -/
  priorDefamationAdminPenaltyWithinTwoYears : FactStatus
  /-- 其他情节严重的情形。 -/
  otherSeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 《法释〔2013〕21号》第2条：认定《刑法》第246条第1款“情节严重”。 -/
@[legal_model] def art2OnlineDefamationSerious :
    LegalModel (Art2SeriousDefamationFacts → FactStatus) :=
  ⟨{ source := ⟨fashi2013_21Provision 2 "1",
        "利用信息网络诽谤他人，具有下列情形之一的，应当认定为刑法第二百四十六条第一款规定的“情节严重”：（一）同一诽谤信息实际被点击、浏览次数达到五千次以上，或者被转发次数达到五百次以上的；（二）造成被害人或者其近亲属精神失常、自残、自杀等严重后果的；（三）二年内曾因诽谤受过行政处罚，又诽谤他人的；（四）其他情节严重的情形。"⟩
     methods := [.literal, .systematic]
     conclusion := "点击浏览满5000次或转发满500次、造成精神失常/自残/自杀等严重后果、二年内因诽谤受行政处罚后又诽谤、或其他严重情节之一成立即满足“情节严重”。"
     scopeNote := "达到“以上”按含本数处理（≥5000、≥500）；第（三）项本身不附传播次数门槛；二年内时间跨度由外部依据公历日期核定。"
     externalFacts := ["实际点击浏览次数、转发次数、严重后果、二年内曾因诽谤受行政处罚记录及其他情节严重事实。"] },
   fun f =>
     (geStatus 5000 f.clickOrViewCount).or
       ((geStatus 500 f.repostCount).or
         (f.severeMentalOrSelfHarm.or
           (f.priorDefamationAdminPenaltyWithinTwoYears.or f.otherSeriousCircumstances)))⟩

theorem art2_serious_est_iff (f : Art2SeriousDefamationFacts) :
    art2OnlineDefamationSerious.expected f = .established ↔
      5000 ≤ f.clickOrViewCount ∨
      500 ≤ f.repostCount ∨
      f.severeMentalOrSelfHarm = .established ∨
      f.priorDefamationAdminPenaltyWithinTwoYears = .established ∨
      f.otherSeriousCircumstances = .established := by
  unfold art2OnlineDefamationSerious
  simp only [or_est_iff, geStatus_est_iff]

theorem art2_serious_neg_iff (f : Art2SeriousDefamationFacts) :
    art2OnlineDefamationSerious.expected f = .negated ↔
      f.clickOrViewCount < 5000 ∧
      f.repostCount < 500 ∧
      f.severeMentalOrSelfHarm = .negated ∧
      f.priorDefamationAdminPenaltyWithinTwoYears = .negated ∧
      f.otherSeriousCircumstances = .negated := by
  unfold art2OnlineDefamationSerious
  simp only [or_neg_iff, geStatus_neg_iff]

theorem art2_thresholds_and_zero_reach_recidivism_edges :
    art2OnlineDefamationSerious.expected ⟨4999, 499, .negated, .negated, .negated⟩ = .negated ∧
    art2OnlineDefamationSerious.expected ⟨5000, 0, .negated, .negated, .negated⟩ = .established ∧
    art2OnlineDefamationSerious.expected ⟨0, 500, .negated, .negated, .negated⟩ = .established ∧
    art2OnlineDefamationSerious.expected ⟨0, 0, .negated, .established, .negated⟩ = .established ∧
    art2OnlineDefamationSerious.expected ⟨0, 0, .negated, .undetermined, .negated⟩ = .undetermined := by
  decide

theorem art2_serious_monotonic_in_reach (f : Art2SeriousDefamationFacts)
    (c2 r2 : Nat) (hc : f.clickOrViewCount ≤ c2) (hr : f.repostCount ≤ r2)
    (h : art2OnlineDefamationSerious.expected f = .established) :
    art2OnlineDefamationSerious.expected { f with clickOrViewCount := c2, repostCount := r2 } = .established := by
  rw [art2_serious_est_iff] at h ⊢
  rcases h with h1 | h2 | h3 | h4 | h5
  · exact Or.inl (Nat.le_trans h1 hc)
  · exact Or.inr (Or.inl (Nat.le_trans h2 hr))
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-- 《法释〔2013〕21号》第4条：一年内多次未经处理累计点击、浏览、转发次数输入。 -/
@[legal_model] structure Art4CumulativeDefamationFacts where
  /-- 是否均发生于一年内且未经处理。 -/
  multipleUnpunishedWithinOneYear : FactStatus
  /-- 多次行为实际点击、浏览次数总和。 -/
  totalClicks : Nat
  /-- 多次行为被转发次数总和。 -/
  totalReposts : Nat
  deriving DecidableEq, Repr

/-- 《法释〔2013〕21号》第4条：一年内多次实施未经处理累计达标认定。 -/
@[legal_model] def art4CumulativeReachQualifies :
    LegalModel (Art4CumulativeDefamationFacts → FactStatus) :=
  ⟨{ source := ⟨fashi2013_21Provision 4 "1",
        "一年内多次实施利用信息网络诽谤他人行为未经处理，诽谤信息实际被点击、浏览、转发次数累计计算构成犯罪的，应当依法定罪处罚。"⟩
     supporting := [
       ⟨art2OnlineDefamationSerious.reading.source, .relatedProvision,
        "累计点击满5000次或累计转发满500次即满足第2条第1项门槛。"⟩]
     methods := [.literal, .systematic]
     conclusion := "一年内多次未经处理的网络诽谤行为，点击浏览累计满5000次或转发累计满500次时满足入罪数量条件。"
     scopeNote := "一年内时间跨度与“未经处理”状态由外部依据案卷核定；仅比较累计总和是否达第2条第1项门槛。"
     externalFacts := ["多次行为是否处于一年内且均未经处理，各次实际点击浏览与转发次数。" ] },
   fun f =>
     f.multipleUnpunishedWithinOneYear.and
       ((geStatus 5000 f.totalClicks).or (geStatus 500 f.totalReposts))⟩

theorem art4_cumulative_est_iff (f : Art4CumulativeDefamationFacts) :
    art4CumulativeReachQualifies.expected f = .established ↔
      f.multipleUnpunishedWithinOneYear = .established ∧
      (5000 ≤ f.totalClicks ∨ 500 ≤ f.totalReposts) := by
  unfold art4CumulativeReachQualifies
  simp only [and_est_iff, or_est_iff, geStatus_est_iff]

theorem art4_cumulative_neg_iff (f : Art4CumulativeDefamationFacts) :
    art4CumulativeReachQualifies.expected f = .negated ↔
      f.multipleUnpunishedWithinOneYear = .negated ∨
      (f.totalClicks < 5000 ∧ f.totalReposts < 500) := by
  unfold art4CumulativeReachQualifies
  simp only [and_neg_iff, or_neg_iff, geStatus_neg_iff]

theorem art4_two_subthreshold_acts_combine_witness :
    art2OnlineDefamationSerious.expected ⟨2500, 250, .negated, .negated, .negated⟩ = .negated ∧
    art4CumulativeReachQualifies.expected ⟨.established, 2500 + 2500, 0⟩ = .established ∧
    art4CumulativeReachQualifies.expected ⟨.established, 0, 250 + 250⟩ = .established ∧
    art4CumulativeReachQualifies.expected ⟨.negated, 5000, 500⟩ = .negated ∧
    art4CumulativeReachQualifies.expected ⟨.undetermined, 5000, 0⟩ = .undetermined := by
  decide

/-! ## 三、自诉转公诉标准与程序分流（第3条；指导意见第12、13条） -/

/-- 《法释〔2013〕21号》第3条与《法发〔2023〕14号》第12条“严重危害社会秩序和国家利益”综合事实。 -/
@[legal_model] structure PublicProsecutionTriggerFacts where
  /-- 第3条第（一）项：引发群体性事件。 -/
  triggersMassIncident : FactStatus
  /-- 第3条第（二）项：引发公共秩序混乱。 -/
  triggersPublicOrderChaos : FactStatus
  /-- 第3条第（三）项：引发民族、宗教冲突。 -/
  triggersEthnicOrReligiousConflict : FactStatus
  /-- 第3条第（四）项：诽谤多人，造成恶劣社会影响。 -/
  defamesMultipleWithBadImpact : FactStatus
  /-- 第3条第（五）项：损害国家形象，严重危害国家利益。 -/
  harmsNationalImageAndInterest : FactStatus
  /-- 第3条第（六）项：造成恶劣国际影响。 -/
  causesBadInternationalImpact : FactStatus
  /-- 第3条第（七）项：其他严重危害社会秩序和国家利益的情形。 -/
  otherSeriousPublicOrStateHarm : FactStatus
  /-- 指导意见第12条第（一）项：造成被害人或者其近亲属精神失常、自杀等严重后果，社会影响恶劣。 -/
  severeVictimConsequenceWithBadImpact : FactStatus
  /-- 指导意见第12条第（二）项：随意以普通公众为侵害对象大范围传播严重破坏网络秩序。 -/
  randomPublicTargetWideSpread : FactStatus
  /-- 指导意见第12条第（四）项：组织指使人员在多个网络平台大量散布且社会影响恶劣。 -/
  multiPlatformOrganizedSpread : FactStatus
  deriving DecidableEq, Repr

/-- 第3条与指导意见第12条：是否触发《刑法》第246条第2款“严重危害社会秩序和国家利益”公诉例外。 -/
@[legal_model] def art3AndGuidance12PublicOrderHarm :
    LegalModel (PublicProsecutionTriggerFacts → FactStatus) :=
  ⟨{ source := ⟨fashi2013_21Provision 3 "1",
        "利用信息网络诽谤他人，具有下列情形之一的，应当认定为刑法第二百四十六条第二款规定的“严重危害社会秩序和国家利益”：（一）引发群体性事件的；（二）引发公共秩序混乱的；（三）引发民族、宗教冲突的；（四）诽谤多人，造成恶劣社会影响的；（五）损害国家形象，严重危害国家利益的；（六）造成恶劣国际影响的；（七）其他严重危害社会秩序和国家利益的情形。"⟩
     supporting := [
       ⟨⟨fafa2023_14Provision 12 "2",
         "实施网络侮辱、诽谤行为，具有下列情形之一的，应当认定为刑法第二百四十六条第二款规定的“严重危害社会秩序”：（1）造成被害人或者其近亲属精神失常、自杀等严重后果，社会影响恶劣的；（2）随意以普通公众为侵害对象，相关信息在网络上大范围传播，引发大量低俗、恶意评论，严重破坏网络秩序，社会影响恶劣的；（3）侮辱、诽谤多人或者多次散布侮辱、诽谤信息，社会影响恶劣的；（4）组织、指使人员在多个网络平台大量散布侮辱、诽谤信息，社会影响恶劣的；（5）其他严重危害社会秩序的情形。"⟩,
        .relatedProvision, "2023年指导意见第12条细化网络侮辱诽谤“严重危害社会秩序”五项标准。"⟩,
       ⟨art246ComplaintRequired.reading.source, .relatedProvision,
        "《刑法》第246条第2款告诉才处理与例外规定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第3条七项或指导意见第12条细化情形任一确立时，即属“严重危害社会秩序和国家利益”，桥接主干第246条第2款时将“告诉才处理”严格否定并转入公诉。"
     scopeNote := "指导意见第12条第（3）项与第3条第（四）项合并对应defamesMultipleWithBadImpact，第（5）项对应otherSeriousPublicOrStateHarm。"
     externalFacts := ["上述十类社会秩序或国家利益严重危害情形是否发生。" ] },
   fun f =>
     f.triggersMassIncident.or
       (f.triggersPublicOrderChaos.or
         (f.triggersEthnicOrReligiousConflict.or
           (f.defamesMultipleWithBadImpact.or
             (f.harmsNationalImageAndInterest.or
               (f.causesBadInternationalImpact.or
                 (f.otherSeriousPublicOrStateHarm.or
                   (f.severeVictimConsequenceWithBadImpact.or
                     (f.randomPublicTargetWideSpread.or f.multiPlatformOrganizedSpread))))))))⟩

theorem art3_guidance12_public_harm_est_iff (f : PublicProsecutionTriggerFacts) :
    art3AndGuidance12PublicOrderHarm.expected f = .established ↔
      f.triggersMassIncident = .established ∨
      f.triggersPublicOrderChaos = .established ∨
      f.triggersEthnicOrReligiousConflict = .established ∨
      f.defamesMultipleWithBadImpact = .established ∨
      f.harmsNationalImageAndInterest = .established ∨
      f.causesBadInternationalImpact = .established ∨
      f.otherSeriousPublicOrStateHarm = .established ∨
      f.severeVictimConsequenceWithBadImpact = .established ∨
      f.randomPublicTargetWideSpread = .established ∨
      f.multiPlatformOrganizedSpread = .established := by
  unfold art3AndGuidance12PublicOrderHarm
  simp only [or_est_iff]

theorem art3_guidance12_public_harm_neg_iff (f : PublicProsecutionTriggerFacts) :
    art3AndGuidance12PublicOrderHarm.expected f = .negated ↔
      f.triggersMassIncident = .negated ∧
      f.triggersPublicOrderChaos = .negated ∧
      f.triggersEthnicOrReligiousConflict = .negated ∧
      f.defamesMultipleWithBadImpact = .negated ∧
      f.harmsNationalImageAndInterest = .negated ∧
      f.causesBadInternationalImpact = .negated ∧
      f.otherSeriousPublicOrStateHarm = .negated ∧
      f.severeVictimConsequenceWithBadImpact = .negated ∧
      f.randomPublicTargetWideSpread = .negated ∧
      f.multiPlatformOrganizedSpread = .negated := by
  unfold art3AndGuidance12PublicOrderHarm
  simp only [or_neg_iff]

/-- 桥接《刑法》第246条第2款 `art246ComplaintRequired` 与《法发〔2023〕14号》第13条程序分流：
第一分量输出“是否仅限告诉才处理”（来自主干第246条第2款）；第二分量输出“是否应转公诉程序”。 -/
@[legal_model] def bridgeComplaintVsPublicProsecution :
    LegalModel (PublicProsecutionTriggerFacts → FactStatus × FactStatus) :=
  ⟨{ source := ⟨fafa2023_14Provision 13 "1",
        "对于严重危害社会秩序的网络侮辱、诽谤行为，公安机关应当依法及时立案。被害人同时向人民法院提起自诉的，人民法院可以请自诉人撤回自诉或者裁定不予受理；已经受理的，应当裁定终止审理，并将相关材料移送公安机关，原自诉人可以作为被害人参与诉讼。"⟩
     supporting := [
       ⟨art246ComplaintRequired.reading.source, .relatedProvision,
        "主干《刑法》第246条第2款告诉才处理模型。"⟩,
       ⟨⟨fafa2023_14Provision 13 "2",
         "对于网络侮辱、诽谤行为，被害人或者其近亲属向公安机关报案，公安机关经审查认为已构成犯罪但不符合公诉条件的，可以告知报案人向人民法院提起自诉。"⟩,
        .relatedProvision, "构成犯罪但不符合公诉条件时告知自诉。"⟩]
     methods := [.systematic]
     conclusion := "公诉例外确立时“告诉才处理”严格否定并转入公诉程序；公诉例外均被否定时“告诉才处理”确立并走自诉；待核时两分量均维持待核。"
     scopeNote := "两分量恒满足相反强克莱尼否定关系，不产生双肯定或双否定冲突。" },
   fun f =>
     let harm := art3AndGuidance12PublicOrderHarm.expected f
     (art246ComplaintRequired.expected ⟨harm⟩, harm)⟩

theorem bridge_complaint_vs_public_components_iff (f : PublicProsecutionTriggerFacts) :
    (bridgeComplaintVsPublicProsecution.expected f).1 = .established ↔
      art3AndGuidance12PublicOrderHarm.expected f = .negated := by
  unfold bridgeComplaintVsPublicProsecution art246ComplaintRequired
  simp [not_est_iff]

theorem bridge_complaint_vs_public_second_eq (f : PublicProsecutionTriggerFacts) :
    (bridgeComplaintVsPublicProsecution.expected f).2 =
      art3AndGuidance12PublicOrderHarm.expected f := rfl

theorem bridge_complaint_vs_public_distinct_witness :
    bridgeComplaintVsPublicProsecution.expected
      ⟨.negated, .negated, .negated, .negated, .negated,
       .negated, .negated, .negated, .negated, .negated⟩ = (.established, .negated) ∧
    bridgeComplaintVsPublicProsecution.expected
      ⟨.negated, .negated, .negated, .negated, .negated,
       .negated, .negated, .established, .negated, .negated⟩ = (.negated, .established) ∧
    bridgeComplaintVsPublicProsecution.expected
      ⟨.negated, .negated, .negated, .negated, .negated,
       .negated, .negated, .negated, .undetermined, .negated⟩ = (.undetermined, .undetermined) := by
  decide

/-! ## 四、寻衅滋事转罪、发帖/删帖敲诈桥接、非法经营金额阶梯与共犯竞合（第5至9条） -/

/-- 《法释〔2013〕21号》第5条：两类网络寻衅滋事转罪事实输入。 -/
@[legal_model] structure Art5PickingQuarrelsFacts where
  /-- 第1款路径：利用信息网络辱骂、恐吓他人。 -/
  onlineAbuseOrIntimidation : FactStatus
  /-- 第1款路径：情节恶劣，破坏社会秩序。 -/
  egregiousAndDisruptsOrder : FactStatus
  /-- 第2款路径：编造虚假信息或明知是编造的虚假信息在信息网络上散布或组织指使散布。 -/
  createsOrSpreadsFalseInfo : FactStatus
  /-- 第2款路径：起哄闹事，造成公共秩序严重混乱。 -/
  incitesTroubleSevereChaos : FactStatus
  deriving DecidableEq, Repr

/-- 《法释〔2013〕21号》第5条：第一分量对应第293条第1款第（二）项，第二分量对应第（四）项。 -/
@[legal_model] def art5OnlinePickingQuarrelsRoutes :
    LegalModel (Art5PickingQuarrelsFacts → FactStatus × FactStatus) :=
  ⟨{ source := ⟨fashi2013_21Provision 5 "1",
        "利用信息网络辱骂、恐吓他人，情节恶劣，破坏社会秩序的，依照刑法第二百九十三条第一款第（二）项的规定，以寻衅滋事罪定罪处罚。"⟩
     supporting := [
       ⟨⟨fashi2013_21Provision 5 "2",
         "编造虚假信息，或者明知是编造的虚假信息，在信息网络上散布，或者组织、指使人员在信息网络上散布，起哄闹事，造成公共秩序严重混乱的，依照刑法第二百九十三条第一款第（四）项的规定，以寻衅滋事罪定罪处罚。"⟩,
        .relatedProvision, "第5条第2款对应第293条第1款第（四）项。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第1款辱骂恐吓须叠加“情节恶劣、破坏社会秩序”；第2款虚假信息散布须叠加“起哄闹事、造成公共秩序严重混乱”，两者各自独立转致《刑法》第293条。"
     scopeNote := "仅核两款转罪路径触发条件，两路径可并行成立或择一成立。"
     externalFacts := ["辱骂恐吓与情节恶劣破坏秩序事实，虚假信息编造散布与起哄闹事严重混乱事实。" ] },
   fun f =>
     (f.onlineAbuseOrIntimidation.and f.egregiousAndDisruptsOrder,
      f.createsOrSpreadsFalseInfo.and f.incitesTroubleSevereChaos)⟩

theorem art5_prong2_est_iff (f : Art5PickingQuarrelsFacts) :
    (art5OnlinePickingQuarrelsRoutes.expected f).1 = .established ↔
      f.onlineAbuseOrIntimidation = .established ∧ f.egregiousAndDisruptsOrder = .established := by
  unfold art5OnlinePickingQuarrelsRoutes; simp [and_est_iff]

theorem art5_prong2_neg_iff (f : Art5PickingQuarrelsFacts) :
    (art5OnlinePickingQuarrelsRoutes.expected f).1 = .negated ↔
      f.onlineAbuseOrIntimidation = .negated ∨ f.egregiousAndDisruptsOrder = .negated := by
  unfold art5OnlinePickingQuarrelsRoutes; simp [and_neg_iff]

theorem art5_prong4_est_iff (f : Art5PickingQuarrelsFacts) :
    (art5OnlinePickingQuarrelsRoutes.expected f).2 = .established ↔
      f.createsOrSpreadsFalseInfo = .established ∧ f.incitesTroubleSevereChaos = .established := by
  unfold art5OnlinePickingQuarrelsRoutes; simp [and_est_iff]

theorem art5_prong4_neg_iff (f : Art5PickingQuarrelsFacts) :
    (art5OnlinePickingQuarrelsRoutes.expected f).2 = .negated ↔
      f.createsOrSpreadsFalseInfo = .negated ∨ f.incitesTroubleSevereChaos = .negated := by
  unfold art5OnlinePickingQuarrelsRoutes; simp [and_neg_iff]

theorem art5_components_distinct_witness :
    art5OnlinePickingQuarrelsRoutes.expected ⟨.established, .established, .established, .negated⟩ =
      (.established, .negated) ∧
    art5OnlinePickingQuarrelsRoutes.expected ⟨.established, .undetermined, .established, .established⟩ =
      (.undetermined, .established) := by
  decide

/-- 《法释〔2013〕21号》第6条 × 《刑法》第274条桥接：
以在信息网络上发布、删除等方式处理网络信息为由威胁要挟索财，接驳主干 `art274ExtortionSentencing`。 -/
@[legal_model] def art6OnlinePostDeleteExtortionBridge :
    LegalModel (FactStatus → ExtortionCase → FactStatus × Option ExtortionCustodialTier) :=
  ⟨{ source := ⟨fashi2013_21Provision 6 "1",
        "以在信息网络上发布、删除等方式处理网络信息为由，威胁、要挟他人，索取公私财物，数额较大，或者多次实施上述行为的，依照刑法第二百七十四条的规定，以敲诈勒索罪定罪处罚。"⟩
     supporting := [
       ⟨art274ExtortionSentencing.reading.source, .relatedProvision,
        "主干《刑法》第274条及《法释〔2013〕10号》定罪与三档量刑模型。"⟩,
       ⟨extortionVictimFaultNonCrimeAndLeniency.reading.source, .authoritativeInterpretation,
        "《法释〔2013〕10号》第6条第2款被害人过错且情节显著轻微出罪与酌情从宽规则。"⟩]
     methods := [.literal, .systematic]
     conclusion := "具备网络发布或删除信息要挟索财手段时，直接依主干第274条模型核定入罪与量刑档位（含《法释〔2013〕10号》第6条出罪与从宽规则）；该手段被否定时本转化路径不成立。"
     scopeNote := "第一参数为“以在信息网络上发布、删除等方式处理网络信息为由威胁要挟索财”；第二参数复用主干 `ExtortionCase`。"
     externalFacts := ["是否以网络发布或删除信息威胁要挟索财，以及主干敲诈勒索案件事实。" ] },
   fun postDeleteThreat c =>
     match postDeleteThreat with
     | .established => art274ExtortionSentencing.expected c
     | .negated => (.negated, none)
     | .undetermined => (.undetermined, none)⟩

theorem art6_bridge_negated_and_undetermined (c : ExtortionCase) :
    art6OnlinePostDeleteExtortionBridge.expected .negated c = (.negated, none) ∧
    art6OnlinePostDeleteExtortionBridge.expected .undetermined c = (.undetermined, none) := by
  exact ⟨rfl, rfl⟩

theorem art6_bridge_victim_fault_minor_excludes_extortion (c : ExtortionCase)
    (hvalid : extortionRegionalStandardValid.expected c.regionalStandard = .established)
    (hthreat : c.coerciveThreatAndIllegalPossessionPurpose = .established)
    (hfault : c.victimHasFaultInOccurrence = .established)
    (hminor : c.manifestlyMinorHarm = .established) :
    art6OnlinePostDeleteExtortionBridge.expected .established c = (.negated, none) := by
  unfold art6OnlinePostDeleteExtortionBridge art274ExtortionSentencing
    extortionVictimFaultNonCrimeAndLeniency
  simp only [hvalid, hthreat, hfault, hminor]
  have hbase : FactStatus.all [FactStatus.established, FactStatus.established,
      (extortionCloseRelativeSafeHarbor.expected c).not,
      (FactStatus.established.and FactStatus.established).not] = .negated := by
    cases extortionCloseRelativeSafeHarbor.expected c <;> decide
  rw [hbase]
  simp [FactStatus.and]

theorem art6_bridge_victim_fault_non_minor_triggers_leniency (c : ExtortionCase)
    (hfault : c.victimHasFaultInOccurrence = .established)
    (hnotminor : c.manifestlyMinorHarm = .negated) :
    extortionVictimFaultNonCrimeAndLeniency.expected c = (.negated, .established) := by
  unfold extortionVictimFaultNonCrimeAndLeniency
  simp [hfault, hnotminor, FactStatus.and, FactStatus.not]

/-- 《法释〔2013〕21号》第7条有偿删帖/有偿发布虚假信息非法经营罪：主体类型。 -/
@[legal_model, legal_non_action] inductive PaidPostActorKind where
  | individual
  | unit
  deriving DecidableEq, Repr

@[legal_model] def paidPostActorKinds : LegalModel (List PaidPostActorKind) :=
  ⟨{ source := ⟨fashi2013_21Provision 7 "1",
        "（一）个人非法经营数额在五万元以上，或者违法所得数额在二万元以上的；（二）单位非法经营数额在十五万元以上，或者违法所得数额在五万元以上的。"⟩
     methods := [.literal]
     conclusion := "第7条对有偿删帖或明知虚假信息有偿发布区分个人与单位两套数额门槛。"
     scopeNote := "区分自然人个人与单位主体；其他构成要件由主模型核心行为字段核定。" },
   [.individual, .unit]⟩

@[legal_model] def paidPostActorKindTerms :
    LegalModel.EnumerationMapping paidPostActorKinds where
  entries := [
    ("个人非法经营数额", [.individual]),
    ("单位非法经营数额", [.unit])]

/-- 《法释〔2013〕21号》第7条非法经营罪档位结果。 -/
@[legal_auxiliary "第7条非法经营罪三档枚举输出"]
inductive Art7IllegalBusinessTier where
  | belowThreshold
  | serious
  | especiallySerious
  deriving DecidableEq, Repr

/-- 《法释〔2013〕21号》第7条事实输入（金额一律为人民币整数“分”）。 -/
@[legal_model] structure Art7PaidPostFacts where
  /-- 违反国家规定、以营利为目的、有偿删帖或明知虚假有偿发布且扰乱市场秩序。 -/
  coreIllegalConduct : FactStatus
  /-- 行为主体为个人或单位。 -/
  actor : PaidPostActorKind
  /-- 非法经营数额（分）。 -/
  turnoverFen : Nat
  /-- 违法所得数额（分）。 -/
  illegalProfitFen : Nat
  deriving DecidableEq, Repr

/-- 《法释〔2013〕21号》第7条：个人（5万/2万，5倍25万/10万）与单位（15万/5万，5倍75万/25万）两档门槛判定。
返回 `(成立状态, 对应档位)`。 -/
@[legal_model] def art7PaidDeletionOrFalsePostTier :
    LegalModel (Art7PaidPostFacts → FactStatus × Option Art7IllegalBusinessTier) :=
  ⟨{ source := ⟨fashi2013_21Provision 7 "1",
        "违反国家规定，以营利为目的，通过信息网络有偿提供删除信息服务，或者明知是虚假信息，通过信息网络有偿提供发布信息等服务，扰乱市场秩序，具有下列情形之一的，属于非法经营行为“情节严重”，依照刑法第二百二十五条第（四）项的规定，以非法经营罪定罪处罚：（一）个人非法经营数额在五万元以上，或者违法所得数额在二万元以上的；（二）单位非法经营数额在十五万元以上，或者违法所得数额在五万元以上的。"⟩
     supporting := [
       ⟨⟨fashi2013_21Provision 7 "2",
         "实施前款规定的行为，数额达到前款规定的数额五倍以上的，应当认定为刑法第二百二十五条规定的“情节特别严重”。"⟩,
        .relatedProvision, "第7条第2款规定达前款数额五倍以上即属“情节特别严重”。"⟩]
     methods := [.literal, .systematic]
     conclusion := "个人经营额≥5万或违法所得≥2万构成情节严重（5倍25万/10万为情节特别严重）；单位经营额≥15万或违法所得≥5万构成情节严重（5倍75万/25万为情节特别严重）。"
     scopeNote := "所有金额以整数分表示，无浮点舍入误差；个人与单位的经营额门槛比为1:3，而违法所得门槛比为2:5（1:2.5）。"
     externalFacts := ["是否违反国家规定以营利为目的实施有偿删帖或明知虚假有偿发布，主体类型，非法经营数额（分）与违法所得数额（分）。" ] },
   fun f =>
     let (t1, p1) := match f.actor with
       | .individual => (5_000_000, 2_000_000)
       | .unit => (15_000_000, 5_000_000)
     let (t2, p2) := (5 * t1, 5 * p1)
     match f.coreIllegalConduct with
     | .established =>
       if t2 ≤ f.turnoverFen ∨ p2 ≤ f.illegalProfitFen then
         (.established, some .especiallySerious)
       else if t1 ≤ f.turnoverFen ∨ p1 ≤ f.illegalProfitFen then
         (.established, some .serious)
       else
         (.negated, some .belowThreshold)
     | .negated => (.negated, none)
     | .undetermined => (.undetermined, none)⟩

theorem art7_individual_exact_fen_edges :
    art7PaidDeletionOrFalsePostTier.expected ⟨.established, .individual, 4_999_999, 1_999_999⟩ =
      (.negated, some .belowThreshold) ∧
    art7PaidDeletionOrFalsePostTier.expected ⟨.established, .individual, 5_000_000, 0⟩ =
      (.established, some .serious) ∧
    art7PaidDeletionOrFalsePostTier.expected ⟨.established, .individual, 0, 2_000_000⟩ =
      (.established, some .serious) ∧
    art7PaidDeletionOrFalsePostTier.expected ⟨.established, .individual, 24_999_999, 9_999_999⟩ =
      (.established, some .serious) ∧
    art7PaidDeletionOrFalsePostTier.expected ⟨.established, .individual, 25_000_000, 0⟩ =
      (.established, some .especiallySerious) ∧
    art7PaidDeletionOrFalsePostTier.expected ⟨.established, .individual, 0, 10_000_000⟩ =
      (.established, some .especiallySerious) := by
  decide

theorem art7_unit_exact_fen_edges_and_asymmetric_ratio :
    art7PaidDeletionOrFalsePostTier.expected ⟨.established, .unit, 14_999_999, 4_999_999⟩ =
      (.negated, some .belowThreshold) ∧
    art7PaidDeletionOrFalsePostTier.expected ⟨.established, .unit, 15_000_000, 0⟩ =
      (.established, some .serious) ∧
    art7PaidDeletionOrFalsePostTier.expected ⟨.established, .unit, 0, 5_000_000⟩ =
      (.established, some .serious) ∧
    art7PaidDeletionOrFalsePostTier.expected ⟨.established, .unit, 74_999_999, 24_999_999⟩ =
      (.established, some .serious) ∧
    art7PaidDeletionOrFalsePostTier.expected ⟨.established, .unit, 75_000_000, 0⟩ =
      (.established, some .especiallySerious) ∧
    art7PaidDeletionOrFalsePostTier.expected ⟨.established, .unit, 0, 25_000_000⟩ =
      (.established, some .especiallySerious) ∧
    -- 非对称比例见证：10万经营额（未达单位15万线）+ 5万违法所得（恰触单位5万线）
    art7PaidDeletionOrFalsePostTier.expected ⟨.established, .unit, 10_000_000, 5_000_000⟩ =
      (.established, some .serious) ∧
    art7PaidDeletionOrFalsePostTier.expected ⟨.established, .unit, 10_000_000, 4_999_999⟩ =
      (.negated, some .belowThreshold) ∧
    art7PaidDeletionOrFalsePostTier.expected ⟨.negated, .unit, 100_000_000, 50_000_000⟩ =
      (.negated, none) ∧
    art7PaidDeletionOrFalsePostTier.expected ⟨.undetermined, .individual, 5_000_000, 0⟩ =
      (.undetermined, none) := by
  decide

theorem art7_individual_established_iff (t p : Nat) :
    (art7PaidDeletionOrFalsePostTier.expected ⟨.established, .individual, t, p⟩).1 = .established ↔
      5_000_000 ≤ t ∨ 2_000_000 ≤ p := by
  unfold art7PaidDeletionOrFalsePostTier
  dsimp only
  split
  · rename_i h1; simp only [true_iff]; omega
  · split
    · rename_i _ h2; simp only [true_iff]; exact h2
    · rename_i _ h2; simp only [reduceCtorEq, false_iff]; exact h2

theorem art7_individual_negated_iff (t p : Nat) :
    (art7PaidDeletionOrFalsePostTier.expected ⟨.established, .individual, t, p⟩).1 = .negated ↔
      t < 5_000_000 ∧ p < 2_000_000 := by
  unfold art7PaidDeletionOrFalsePostTier
  dsimp only
  split
  · rename_i h1; simp only [reduceCtorEq, false_iff]; omega
  · split
    · rename_i _ h2; simp only [reduceCtorEq, false_iff]; omega
    · rename_i _ h2; simp only [true_iff]; omega

theorem art7_unit_established_iff (t p : Nat) :
    (art7PaidDeletionOrFalsePostTier.expected ⟨.established, .unit, t, p⟩).1 = .established ↔
      15_000_000 ≤ t ∨ 5_000_000 ≤ p := by
  unfold art7PaidDeletionOrFalsePostTier
  dsimp only
  split
  · rename_i h1; simp only [true_iff]; omega
  · split
    · rename_i _ h2; simp only [true_iff]; exact h2
    · rename_i _ h2; simp only [reduceCtorEq, false_iff]; exact h2

theorem art7_unit_negated_iff (t p : Nat) :
    (art7PaidDeletionOrFalsePostTier.expected ⟨.established, .unit, t, p⟩).1 = .negated ↔
      t < 15_000_000 ∧ p < 5_000_000 := by
  unfold art7PaidDeletionOrFalsePostTier
  dsimp only
  split
  · rename_i h1; simp only [reduceCtorEq, false_iff]; omega
  · split
    · rename_i _ h2; simp only [reduceCtorEq, false_iff]; omega
    · rename_i _ h2; simp only [true_iff]; omega

theorem art7_asymmetric_profit_to_turnover_ratio (t p : Nat) :
    (5_000_000 ≤ t ∧ 2_000_000 ≤ p → 2 * t = 5 * p → t = 5_000_000 → p = 2_000_000) ∧
    (15_000_000 ≤ t ∧ 5_000_000 ≤ p → t = 3 * p → t = 15_000_000 → p = 5_000_000) ∧
    (art7PaidDeletionOrFalsePostTier.expected ⟨.established, .individual, 5_000_000, 1_999_999⟩).1 = .established ∧
    (art7PaidDeletionOrFalsePostTier.expected ⟨.established, .unit, 10_000_000, 5_000_000⟩).1 = .established := by
  refine ⟨by omega, by omega, by decide, by decide⟩

/-- 《法释〔2013〕21号》第8条：明知帮助犯共同犯罪事实输入。 -/
@[legal_model] structure Art8AccompliceFacts where
  /-- 明知他人利用信息网络实施诽谤、寻衅滋事、敲诈勒索、非法经营等犯罪。 -/
  knowsPrincipalOnlineCrime : FactStatus
  /-- 提供资金支持。 -/
  providesFunding : FactStatus
  /-- 提供场所支持。 -/
  providesVenue : FactStatus
  /-- 提供技术支持等帮助。 -/
  providesTechSupport : FactStatus
  deriving DecidableEq, Repr

/-- 《法释〔2013〕21号》第8条：明知他人实施上述网络犯罪并提供资金、场所或技术支持的，以共同犯罪论处。 -/
@[legal_model] def art8OnlineCrimeAccomplice :
    LegalModel (Art8AccompliceFacts → FactStatus) :=
  ⟨{ source := ⟨fashi2013_21Provision 8 "1",
        "明知他人利用信息网络实施诽谤、寻衅滋事、敲诈勒索、非法经营等犯罪，为其提供资金、场所、技术支持等帮助的，以共同犯罪论处。"⟩
     methods := [.literal]
     conclusion := "明知正犯实施上述网络犯罪，且提供资金、场所或技术支持等帮助之一的，按共同犯罪论处。"
     scopeNote := "仅核明知与三类典型帮助行为要件；“等帮助”及正犯具体罪名与主从犯划分由外部事实核定。"
     externalFacts := ["帮助者主观明知状态及是否提供资金、场所、技术支持等帮助。" ] },
   fun f =>
     f.knowsPrincipalOnlineCrime.and
       (f.providesFunding.or (f.providesVenue.or f.providesTechSupport))⟩

theorem art8_accomplice_est_iff (f : Art8AccompliceFacts) :
    art8OnlineCrimeAccomplice.expected f = .established ↔
      f.knowsPrincipalOnlineCrime = .established ∧
      (f.providesFunding = .established ∨ f.providesVenue = .established ∨ f.providesTechSupport = .established) := by
  unfold art8OnlineCrimeAccomplice
  simp only [and_est_iff, or_est_iff]

theorem art8_accomplice_neg_iff (f : Art8AccompliceFacts) :
    art8OnlineCrimeAccomplice.expected f = .negated ↔
      f.knowsPrincipalOnlineCrime = .negated ∨
      (f.providesFunding = .negated ∧ f.providesVenue = .negated ∧ f.providesTechSupport = .negated) := by
  unfold art8OnlineCrimeAccomplice
  simp only [and_neg_iff, or_neg_iff]

theorem art8_accomplice_edges :
    art8OnlineCrimeAccomplice.expected ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art8OnlineCrimeAccomplice.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art8OnlineCrimeAccomplice.expected ⟨.undetermined, .established, .negated, .negated⟩ = .undetermined ∧
    art8OnlineCrimeAccomplice.expected ⟨.established, .negated, .negated, .negated⟩ = .negated := by
  decide

/-- 《法释〔2013〕21号》第9条竞合从一重处断输入（比较拟适用罪名最高有期徒刑月数）。 -/
@[legal_model] structure Art9ConcurrencyFacts where
  /-- 本解释罪名（诽谤/寻衅滋事/敲诈勒索/非法经营）是否成立。 -/
  primaryOffenceEstablished : FactStatus
  /-- 本解释罪名对应法定最高有期徒刑月数。 -/
  primaryMaxMonths : Nat
  /-- 是否同时构成第221条、第278条、第291条之一等其他罪名。 -/
  concurrentOtherEstablished : FactStatus
  /-- 并存其他罪名对应法定最高有期徒刑月数。 -/
  concurrentMaxMonths : Nat
  deriving DecidableEq, Repr

/-- 《法释〔2013〕21号》第9条：同时触犯数罪时依照处罚较重的规定定罪处罚（返回择重后的最高月数）。 -/
@[legal_model] def art9HeavierOffenceMaxMonths :
    LegalModel (Art9ConcurrencyFacts → Option Nat) :=
  ⟨{ source := ⟨fashi2013_21Provision 9 "1",
        "利用信息网络实施诽谤、寻衅滋事、敲诈勒索、非法经营犯罪，同时又构成刑法第二百二十一条规定的损害商业信誉、商品声誉罪，第二百七十八条规定的煽动暴力抗拒法律实施罪，第二百九十一条之一规定的编造、故意传播虚假恐怖信息罪等犯罪的，依照处罚较重的规定定罪处罚。"⟩
     methods := [.literal, .systematic]
     conclusion := "同时构成第221条、第278条、第291条之一等罪名时，择法定刑较重者定罪处罚（取两者最高月数较大值）；任一罪名未决时不提前坍缩为单罪。"
     scopeNote := "第221条基本档24个月、第246条36个月、第278条基本档60个月、第291条之一第1款基本档60个月/严重后果180个月；具体宣告刑另由总则与分则核定。"
     externalFacts := ["两罪是否同时成立及各自对应档位的法定最高主刑月数。" ] },
   fun f =>
     match f.primaryOffenceEstablished, f.concurrentOtherEstablished with
     | .established, .established => some (max f.primaryMaxMonths f.concurrentMaxMonths)
     | .established, .negated => some f.primaryMaxMonths
     | .negated, .established => some f.concurrentMaxMonths
     | _, _ => none⟩

theorem art9_concurrency_heavier_wins (f : Art9ConcurrencyFacts)
    (hp : f.primaryOffenceEstablished = .established)
    (hc : f.concurrentOtherEstablished = .established) :
    art9HeavierOffenceMaxMonths.expected f = some (max f.primaryMaxMonths f.concurrentMaxMonths) := by
  unfold art9HeavierOffenceMaxMonths
  simp [hp, hc]

theorem art9_single_branch_and_article (f : Art9ConcurrencyFacts) :
    art9HeavierOffenceMaxMonths.reading.source.provision.article = .ordinary 9 ∧
    (f.primaryOffenceEstablished = .established → f.concurrentOtherEstablished = .negated →
      art9HeavierOffenceMaxMonths.expected f = some f.primaryMaxMonths) ∧
    (f.primaryOffenceEstablished = .negated → f.concurrentOtherEstablished = .established →
      art9HeavierOffenceMaxMonths.expected f = some f.concurrentMaxMonths) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro hp hc; unfold art9HeavierOffenceMaxMonths; simp [hp, hc]
  · intro hp hc; unfold art9HeavierOffenceMaxMonths; simp [hp, hc]

theorem art9_concurrency_concrete_statute_witness :
    -- 诽谤（36月）与第221条损害商业信誉（24月）竞合 → 诽谤更重
    art9HeavierOffenceMaxMonths.expected ⟨.established, 36, .established, 24⟩ = some 36 ∧
    -- 诽谤（36月）与第291条之一第1款（60月）竞合 → 第291条之一更重
    art9HeavierOffenceMaxMonths.expected ⟨.established, 36, .established, 60⟩ = some 60 ∧
    -- 并存罪名待核时返回 none（不静默吞并）
    art9HeavierOffenceMaxMonths.expected ⟨.established, 36, .undetermined, 60⟩ = none := by
  decide

/-! ## 五、网络暴力五项法定从重处罚情形（指导意见第8条） -/

/-- 《法发〔2023〕14号》第8条列举的五项网络暴力依法从重处罚情形。 -/
@[legal_model, legal_non_action] inductive CyberViolenceAggravationFactor where
  | targetsMinorOrDisabled
  | hiresWaterArmyOrThugs
  | fabricatesSexualTopic
  | usesDeepSynthesisAi
  | initiatedByServiceProvider
  deriving DecidableEq, Repr

@[legal_model] def cyberViolenceAggravationFactors :
    LegalModel (List CyberViolenceAggravationFactor) :=
  ⟨{ source := ⟨fafa2023_14Provision 8 "1",
        "实施网络暴力违法犯罪，具有下列情形之一的，依法从重处罚：（1）针对未成年人、残疾人实施的；（2）组织“水军”、“打手”或者其他人员实施的；（3）编造“涉性”话题侵害他人人格尊严的；（4）利用“深度合成”等生成式人工智能技术发布违法信息的；（5）网络服务提供者发起、组织的。"⟩
     methods := [.literal]
     conclusion := "第8条明确列出五项依法从重处罚情形，包含编造“涉性”话题与利用“深度合成”生成式人工智能技术发布违法信息。"
     scopeNote := "五项从重情形适用于已构成网络暴力违法或犯罪之案件；不单独替代入罪要件。" },
   [.targetsMinorOrDisabled, .hiresWaterArmyOrThugs, .fabricatesSexualTopic,
    .usesDeepSynthesisAi, .initiatedByServiceProvider]⟩

@[legal_model] def cyberViolenceAggravationFactorTerms :
    LegalModel.EnumerationMapping cyberViolenceAggravationFactors where
  entries := [
    ("针对未成年人、残疾人", [.targetsMinorOrDisabled]),
    ("组织“水军”、“打手”", [.hiresWaterArmyOrThugs]),
    ("编造“涉性”话题", [.fabricatesSexualTopic]),
    ("利用“深度合成”", [.usesDeepSynthesisAi]),
    ("网络服务提供者发起、组织", [.initiatedByServiceProvider])]

/-- 《法发〔2023〕14号》第8条：基础违法犯罪确立且五项法定从重情形之一确立时，触发依法从重处罚。 -/
@[legal_model] def guidanceArt8AggravatedPunishment :
    LegalModel (FactStatus → (CyberViolenceAggravationFactor → FactStatus) → FactStatus) :=
  ⟨{ source := cyberViolenceAggravationFactors.reading.source
     methods := [.literal, .systematic]
     conclusion := "在基础网络暴力违法犯罪确立前提下，具备第8条五项情形中任一项即依法从重处罚；基础违法犯罪否定或五项均否定时不触发从重。"
     scopeNote := "基础违法犯罪与任一从重事实待核且无明确否定时维持待核，不静默塌陷为否定。"
     externalFacts := ["是否构成基础网络暴力违法犯罪及五项法定从重情形是否发生。" ] },
   fun base factor =>
     base.and
       ((factor .targetsMinorOrDisabled).or
         ((factor .hiresWaterArmyOrThugs).or
           ((factor .fabricatesSexualTopic).or
             ((factor .usesDeepSynthesisAi).or (factor .initiatedByServiceProvider)))))⟩

theorem guidance_art8_aggravated_est_iff
    (base : FactStatus) (factor : CyberViolenceAggravationFactor → FactStatus) :
    guidanceArt8AggravatedPunishment.expected base factor = .established ↔
      base = .established ∧
      (factor .targetsMinorOrDisabled = .established ∨
       factor .hiresWaterArmyOrThugs = .established ∨
       factor .fabricatesSexualTopic = .established ∨
       factor .usesDeepSynthesisAi = .established ∨
       factor .initiatedByServiceProvider = .established) := by
  unfold guidanceArt8AggravatedPunishment
  simp only [and_est_iff, or_est_iff]

theorem guidance_art8_aggravated_neg_iff
    (base : FactStatus) (factor : CyberViolenceAggravationFactor → FactStatus) :
    guidanceArt8AggravatedPunishment.expected base factor = .negated ↔
      base = .negated ∨
      (factor .targetsMinorOrDisabled = .negated ∧
       factor .hiresWaterArmyOrThugs = .negated ∧
       factor .fabricatesSexualTopic = .negated ∧
       factor .usesDeepSynthesisAi = .negated ∧
       factor .initiatedByServiceProvider = .negated) := by
  unfold guidanceArt8AggravatedPunishment
  simp only [and_neg_iff, or_neg_iff]

theorem guidance_art8_sexual_and_ai_edges :
    guidanceArt8AggravatedPunishment.expected .established
      (fun k => if k = .fabricatesSexualTopic then .established else .negated) = .established ∧
    guidanceArt8AggravatedPunishment.expected .established
      (fun k => if k = .usesDeepSynthesisAi then .established else .negated) = .established ∧
    guidanceArt8AggravatedPunishment.expected .established (fun _ => .negated) = .negated ∧
    guidanceArt8AggravatedPunishment.expected .negated (fun _ => .established) = .negated ∧
    guidanceArt8AggravatedPunishment.expected .established
      (fun k => if k = .fabricatesSexualTopic then .undetermined else .negated) = .undetermined := by
  decide

end CnLaw.Semantics.Criminal.GeneralProvisions.NetworkDefamationAndCyberViolence
