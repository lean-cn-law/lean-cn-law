import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国涉外民事关系法律适用法 — 第六章债权合同法律适用（第41—43条）

2010-10-28 第十一届全国人大常委会第十七次会议通过（主席令第三十六号），
自 2011-04-01 起施行，全法 52 条；施行以来未修正，本区间条号无位移。

本专题为第六章「债权」中合同法律适用的第41—43条，共三条：第41条合同准据法的
当事人意思自治与最密切联系补充；第42条消费者合同的保护性法律适用；第43条劳动
合同与劳务派遣的法律适用。官方全文经最高人民法院国际商事法庭
（cicc.court.gov.cn）、最高人民法院公报（gongbao.court.gov.cn）、正义智库、
广西壮族自治区政府门户网站、郏县人民法院五处逐字双向核对，与仓库固定镜像
CnLawNational.N.CivilCommercial.S022（施行日 2011-04-01，Layer-2 霍菲尔德规范层，
57 款 i_0—i_56，其中 i_45—i_47 对应 s_41—s_43）逐字一致；gov.cn 与人大网旧正文
链接本轮跳转首页，已回退上述五源与镜像。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第41条两层分列：第一款「可以协议选择」为裁量授权（许可），非羁束义务；
   第二款「当事人没有选择的」为门控（fail-closed），须先确认无选择方进入
   客观连接点；「履行义务最能体现该合同特征的一方当事人经常居所地法律」与
   「其他与该合同有最密切联系的法律」为择一 or（established 主导），二者皆
   negated 才不触发，任一 undetermined 且另一非 established 保持未定。意思自治
   与客观补充分列，不静默把授权写成义务，也不静默取消当事人选择。
2. 第42条消费者合同：默认「适用消费者经常居所地法律」为羁束规则；后段两项
   「消费者选择适用商品、服务提供地法律」与「经营者在消费者经常居所地没有从事
   相关经营活动」为择一 or（established 主导）触发转向商品、服务提供地法律。
   注意镜像引文以分号截断（止于「消费者经常居所地法律；」），后段以独立 legal_source
   逐字登记；「经营者……没有从事相关经营活动」为事实否定态，以 negated 输入
   表示「确实未从事」，不臆断经营者是否从事。默认规则与例外规则分列，不静默消解保护性例外。
3. 第43条劳动合同与劳务派遣分列（术语相对性）：劳动合同以「劳动者工作地法律」
   为原则，「难以确定劳动者工作地」为补充门控（fail-closed），须先确认工作地
   难以确定方转向用人单位主营业地法律，不臆断工作地是否可确定；劳务派遣
   「可以适用劳务派出地法律」为裁量授权（许可），非羁束义务，不与劳动合同
   的羁束规则混同。三个连接点（工作地、主营业地、派出地）分别绑定各自主体，
   不抽象为单一全局「履行地」谓词。

术语相对性：「合同」「消费者合同」「劳动合同」「劳务派遣」「经常居所地」
「最密切联系」「经营者」「劳动者」均限定涉外民事关系法律适用法第六章本专题
命名空间，不与民法典合同编、消费者权益保护法、劳动合同法中的同名术语共享
全局谓词。

三值语义一律复用 Organization.FactStatus 强克莱尼：
negated 主导 and、established 主导 or、not 保持 undetermined；
范围外返回未定（undetermined），不得编码为禁止或义务否定。
当事人是否选择、经营者是否从事经营、工作地是否可确定、最密切联系地等
事实均由外部核定，模型不臆断。
-/

namespace CnLaw.Semantics.CivilCommercial.ForeignRelations.ContractGoverningLaw
open CnLaw CnLaw.Organization

-- ============ 第41条 合同准据法：意思自治与最密切联系补充 ============

@[legal_source] def srcArt41p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 41, "1"⟩
  quotation := "当事人可以协议选择合同适用的法律。"

@[legal_source] def srcArt41p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 41, "1"⟩
  quotation := "当事人没有选择的，适用履行义务最能体现该合同特征的一方当事人经常居所地法律或者其他与该合同有最密切联系的法律。"

/-- 第41条第一款：当事人可以协议选择合同适用的法律（裁量授权，非羁束义务）。 -/
@[legal_model] def partyChoicePermission : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt41p1
     methods := [.literal]
     conclusion := "当事人可以协议选择合同适用的法律。"
     scopeNote := "输入为「当事人是否已依法协议选择合同适用法律」：established→选择成立；negated→未选择（则转入第二款客观连接点）；undetermined→保持未定。『可以』为裁量授权许可非羁束义务，不编码为当事人必须选择，不与义务混同。"
     externalFacts := ["当事人是否已依法就合同适用法律作出协议选择", "所选法律是否为法律所允许"] },
   fun chosen => chosen⟩

theorem partyChoicePermission_identity (a : FactStatus) :
    partyChoicePermission.expected a = a := by rfl

theorem partyChoicePermission_is_permission_not_duty :
    partyChoicePermission.expected .undetermined = .undetermined := by decide

theorem partyChoicePermission_established :
    partyChoicePermission.expected .established = .established := by decide

/-- 第41条第二款：无选择时适用特征履行方经常居所地法或最密切联系法（门控 + 择一 or）。 -/
@[legal_model] def characteristicOrClosestConnection : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt41p2
     methods := [.literal, .systematic]
     supporting := [⟨srcArt41p1, .relatedProvision,
       "第41条第一款当事人意思自治与第二款客观补充构成顺位：有协议选择依选择，无协议选择方进入特征履行方经常居所地法或最密切联系法。"⟩]
     conclusion := "当事人没有选择的，适用履行义务最能体现该合同特征的一方当事人经常居所地法律或者其他与该合同有最密切联系的法律。"
     scopeNote := "输入一为「当事人没有选择」（门控），输入二为「存在特征履行方经常居所地法律」，输入三为「存在其他最密切联系法律」。须先确认无选择（输入一 established，fail-closed），再在两项连接点择一 or（established 主导）；无选择未确认（negated）则整个补充不触发，保持 negated，不静默越过当事人选择。两项连接点皆 negated 才不触发，任一 undetermined 且另一非 established 保持未定。『最密切联系』为开放概念，外部核定。"
     assumptions := ["以 established 表示『当事人没有选择』；是否已选择由有权机关外部核定。"]
     externalFacts := ["当事人是否没有选择合同适用法律", "是否存在履行义务最能体现合同特征的当事人及其经常居所地法律", "是否存在其他与该合同有最密切联系的法律"] },
   fun noChoice charPerf closest => noChoice.and (charPerf.or closest)⟩

theorem characteristicOrClosestConnection_established_iff (a b c : FactStatus) :
    characteristicOrClosestConnection.expected a b c = .established ↔
      a = .established ∧ (b = .established ∨ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem characteristicOrClosestConnection_gate_fail_closed (b c : FactStatus) :
    characteristicOrClosestConnection.expected .negated b c = .negated := by
  cases b <;> cases c <;> decide

theorem characteristicOrClosestConnection_both_connections_negated :
    characteristicOrClosestConnection.expected .established .negated .negated = .negated := by decide

theorem characteristicOrClosestConnection_undetermined :
    characteristicOrClosestConnection.expected .established .undetermined .negated = .undetermined := by decide

-- ============ 第42条 消费者合同 ============

@[legal_source] def srcArt42p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 42, "1"⟩
  quotation := "消费者合同，适用消费者经常居所地法律；"

@[legal_source] def srcArt42p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 42, "1"⟩
  quotation := "消费者选择适用商品、服务提供地法律或者经营者在消费者经常居所地没有从事相关经营活动的，适用商品、服务提供地法律。"

/-- 第42条前段：消费者合同适用消费者经常居所地法律（羁束规则，恒等映射）。 -/
@[legal_model] def consumerDomicileRule : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt42p1
     methods := [.literal]
     conclusion := "消费者合同，适用消费者经常居所地法律。"
     scopeNote := "输入为「是否为消费者合同且应适用消费者经常居所地法律」：established→该保护性规则适用成立；negated→不构成消费者合同或不适用该默认规则；undetermined→保持未定。本模型只表达默认保护性规则是否成立，不判断后段例外是否推翻它（见 consumerProviderLocationException）。"
     externalFacts := ["合同是否构成消费者合同", "消费者经常居所地法律为何"] },
   fun isConsumer => isConsumer⟩

theorem consumerDomicileRule_identity (a : FactStatus) :
    consumerDomicileRule.expected a = a := by rfl

theorem consumerDomicileRule_established :
    consumerDomicileRule.expected .established = .established := by decide

theorem consumerDomicileRule_undetermined :
    consumerDomicileRule.expected .undetermined = .undetermined := by decide

/-- 第42条后段：消费者选择或经营者未在当地经营的，适用商品、服务提供地法律（择一 or）。 -/
@[legal_model] def consumerProviderLocationException : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt42p2
     methods := [.literal, .purposive]
     supporting := [⟨srcArt42p1, .relatedProvision,
       "第42条前段消费者经常居所地法为保护性默认，后段两项择一为转向商品、服务提供地法的例外；保护性目的解释要求例外由消费者选择或经营者未在当地经营触发。"⟩]
     conclusion := "消费者选择适用商品、服务提供地法律或者经营者在消费者经常居所地没有从事相关经营活动的，适用商品、服务提供地法律。"
     scopeNote := "输入一为「消费者选择适用商品、服务提供地法律」，输入二为「经营者在消费者经常居所地没有从事相关经营活动」，二择一 or（established 主导）：任一 established→转向商品、服务提供地法成立；两项皆 negated→不触发例外，维持前段默认；任一 undetermined 且另一非 established→保持未定。第二输入以 established 表示『确实未从事相关经营』，属事实否定态的外部核定，不臆断经营者是否从事。默认规则与例外规则分列，例成立时按后段转向，不静默消解保护性例外。"
     assumptions := ["以 established 表示『经营者确实未在消费者经常居所地从事相关经营活动』；是否从事由外部核定。"]
     externalFacts := ["消费者是否选择适用商品、服务提供地法律", "经营者是否在消费者经常居所地从事相关经营活动"] },
   fun chosen noLocalBusiness => chosen.or noLocalBusiness⟩

theorem consumerProviderLocationException_established_iff (a b : FactStatus) :
    consumerProviderLocationException.expected a b = .established ↔
      a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem consumerProviderLocationException_both_negated :
    consumerProviderLocationException.expected .negated .negated = .negated := by decide

theorem consumerProviderLocationException_undetermined :
    consumerProviderLocationException.expected .undetermined .negated = .undetermined := by decide

-- ============ 第43条 劳动合同与劳务派遣 ============

@[legal_source] def srcArt43p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 43, "1"⟩
  quotation := "劳动合同，适用劳动者工作地法律；"

@[legal_source] def srcArt43p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 43, "1"⟩
  quotation := "难以确定劳动者工作地的，适用用人单位主营业地法律。"

@[legal_source] def srcArt43p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_022", "2011-04-01", 43, "1"⟩
  quotation := "劳务派遣，可以适用劳务派出地法律。"

/-- 第43条前段：劳动合同适用劳动者工作地法律（羁束规则，恒等映射）。 -/
@[legal_model] def laborWorkLocationRule : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt43p1
     methods := [.literal]
     conclusion := "劳动合同，适用劳动者工作地法律。"
     scopeNote := "输入为「是否为劳动合同且工作地可确定并适用工作地法」：established→劳动合同适用劳动者工作地法成立；negated→不构成劳动合同或工作地规则不适用；undetermined→保持未定。工作地难以确定时转入后段补充（见 employerPrincipalPlaceFallback）；不与劳务派遣规则混同。"
     externalFacts := ["合同是否构成劳动合同", "劳动者工作地及其法律为何"] },
   fun isLabor => isLabor⟩

theorem laborWorkLocationRule_identity (a : FactStatus) :
    laborWorkLocationRule.expected a = a := by rfl

theorem laborWorkLocationRule_established :
    laborWorkLocationRule.expected .established = .established := by decide

theorem laborWorkLocationRule_undetermined :
    laborWorkLocationRule.expected .undetermined = .undetermined := by decide

/-- 第43条中段：难以确定劳动者工作地时适用用人单位主营业地法律（补充门控 fail-closed）。 -/
@[legal_model] def employerPrincipalPlaceFallback : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt43p2
     methods := [.literal, .systematic]
     supporting := [⟨srcArt43p1, .relatedProvision,
       "第43条前段劳动者工作地法为原则，中段『难以确定劳动者工作地』为转向用人单位主营业地法的补充门控。"⟩]
     conclusion := "难以确定劳动者工作地的，适用用人单位主营业地法律。"
     scopeNote := "输入为「劳动者工作地是否难以确定」：established→补充规则适用，转向用人单位主营业地法；negated→工作地可确定，不触发补充，维持前段工作地法；undetermined→未核定工作地是否可确定时保持未定（fail-closed），不臆断工作地已可确定或直接跳到主营业地法。与主营业地法的主体相对性：用人单位主营业地 ≠ 劳动者工作地。"
     assumptions := ["以 established 表示『劳动者工作地难以确定』；是否难以确定由有权机关外部核定。"]
     externalFacts := ["劳动者工作地是否难以确定", "用人单位主营业地及其法律为何"] },
   fun hardToDetermine => hardToDetermine⟩

theorem employerPrincipalPlaceFallback_identity (a : FactStatus) :
    employerPrincipalPlaceFallback.expected a = a := by rfl

theorem employerPrincipalPlaceFallback_established :
    employerPrincipalPlaceFallback.expected .established = .established := by decide

theorem employerPrincipalPlaceFallback_not_triggered_when_determinable :
    employerPrincipalPlaceFallback.expected .negated = .negated := by decide

theorem employerPrincipalPlaceFallback_undetermined :
    employerPrincipalPlaceFallback.expected .undetermined = .undetermined := by decide

/-- 第43条后段：劳务派遣可以适用劳务派出地法律（裁量授权，非羁束义务）。 -/
@[legal_model] def dispatchPermission : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt43p3
     methods := [.literal]
     conclusion := "劳务派遣，可以适用劳务派出地法律。"
     scopeNote := "输入为「是否为劳务派遣且可适用劳务派出地法律」：established→可适用成立；negated→不构成劳务派遣或不适用派出地法；undetermined→保持未定。『可以』为裁量授权许可非羁束义务，不编码为必须适用派出地法；与劳动合同的羁束规则分列，术语相对性：劳务派出地 ≠ 劳动者工作地 ≠ 用人单位主营业地。"
     externalFacts := ["是否构成劳务派遣", "是否符合适用劳务派出地法律的条件"] },
   fun isDispatch => isDispatch⟩

theorem dispatchPermission_identity (a : FactStatus) :
    dispatchPermission.expected a = a := by rfl

theorem dispatchPermission_is_permission_not_duty :
    dispatchPermission.expected .undetermined = .undetermined := by decide

theorem dispatchPermission_established :
    dispatchPermission.expected .established = .established := by decide

end CnLaw.Semantics.CivilCommercial.ForeignRelations.ContractGoverningLaw
