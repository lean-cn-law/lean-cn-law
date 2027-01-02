import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百九十一条：聚众扰乱公共场所秩序、交通秩序罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章第二百九十一条：

聚众扰乱车站、码头、民用航空站、商场、公园、影剧院、展览会、运动场或者其他公共场所秩序，聚众堵塞交通或者破坏交通秩序，抗拒、阻碍国家治安管理工作人员依法执行职务，情节严重的，对首要分子，处五年以下有期徒刑、拘役或者管制。

本模块按「构成要件 → 处罚对象（首要分子）→ 有期徒刑幅度」核验第291条：
本模型将两类聚众行为读为至少具备其一，按下式核验构成要件：
“（聚众扰乱公共场所秩序 ∨ 聚众堵塞交通或者破坏交通秩序） ∧ 抗拒、阻碍国家治安管理工作人员依法执行职务 ∧ 情节严重”；
本条仅对首要分子处罚；有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月）。
拘役、管制不在本模型。

本模块不认定立法缺陷。“公共场所秩序”“堵塞交通或者破坏交通秩序”“国家治安管理工作人员”“依法执行职务”
“情节严重”“首要分子”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPublicPlaceTrafficDisorder

open CnLaw CnLaw.Organization

/-! ## 一、第291条：聚众扰乱公共场所秩序、交通秩序罪的构成要件 -/

@[legal_model] structure PublicPlaceTrafficDisorderFacts where
  /-- 聚众扰乱车站、码头、民用航空站、商场、公园、影剧院、展览会、运动场或者其他公共场所秩序。 -/
  assemblesCrowdToDisturbPublicPlaceOrder : FactStatus
  /-- 聚众堵塞交通或者破坏交通秩序。 -/
  assemblesCrowdToBlockTrafficOrDisruptTrafficOrder : FactStatus
  /-- 抗拒、阻碍国家治安管理工作人员依法执行职务。 -/
  resistsOrObstructsPublicOrderOfficerInLawfulDuty : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art291Elements :
    LegalModel (PublicPlaceTrafficDisorderFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 291 "1"
       "聚众扰乱车站、码头、民用航空站、商场、公园、影剧院、展览会、运动场或者其他公共场所秩序，聚众堵塞交通或者破坏交通秩序，抗拒、阻碍国家治安管理工作人员依法执行职务，情节严重的，对首要分子，处五年以下有期徒刑、拘役或者管制。"
     methods := [.literal]
     conclusion := "（聚众扰乱公共场所秩序 ∨ 聚众堵塞交通或者破坏交通秩序） ∧ 抗拒、阻碍国家治安管理工作人员依法执行职务 ∧ 情节严重的，第291条聚众扰乱公共场所秩序、交通秩序罪的构成要件成立；两类聚众行为均被否定，或抗拒、阻碍依法执行职务与情节严重中任一项被否定的，构成要件不成立。"
     scopeNote := "本模型将两类聚众行为读作择一，允许并存。两类行为均须另外满足抗拒、阻碍依法执行职务及情节严重两个条件。“公共场所秩序”“堵塞交通或者破坏交通秩序”“国家治安管理工作人员”“依法执行职务”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否聚众扰乱公共场所秩序，是否聚众堵塞交通或者破坏交通秩序，是否抗拒、阻碍国家治安管理工作人员依法执行职务，是否情节严重。"] },
   fun f =>
     ((f.assemblesCrowdToDisturbPublicPlaceOrder.or
       f.assemblesCrowdToBlockTrafficOrDisruptTrafficOrder).and
       f.resistsOrObstructsPublicOrderOfficerInLawfulDuty).and
       f.seriousCircumstances⟩

theorem art291_elements_iff (f : PublicPlaceTrafficDisorderFacts) :
    art291Elements.expected f = .established ↔
      ((f.assemblesCrowdToDisturbPublicPlaceOrder = .established ∨
        f.assemblesCrowdToBlockTrafficOrDisruptTrafficOrder = .established) ∧
        f.resistsOrObstructsPublicOrderOfficerInLawfulDuty = .established) ∧
        f.seriousCircumstances = .established := by
  unfold art291Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art291_elements_negated_iff (f : PublicPlaceTrafficDisorderFacts) :
    art291Elements.expected f = .negated ↔
      ((f.assemblesCrowdToDisturbPublicPlaceOrder = .negated ∧
        f.assemblesCrowdToBlockTrafficOrDisruptTrafficOrder = .negated) ∨
        f.resistsOrObstructsPublicOrderOfficerInLawfulDuty = .negated) ∨
        f.seriousCircumstances = .negated := by
  unfold art291Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art291_elements_edges :
    art291Elements.expected ⟨.established, .established, .established, .established⟩ =
        .established ∧
    art291Elements.expected ⟨.established, .negated, .established, .established⟩ = .established ∧
    art291Elements.expected ⟨.negated, .established, .established, .established⟩ = .established ∧
    art291Elements.expected ⟨.negated, .negated, .established, .established⟩ = .negated ∧
    art291Elements.expected ⟨.undetermined, .established, .established, .established⟩ =
        .established ∧
    art291Elements.expected ⟨.negated, .undetermined, .established, .established⟩ =
        .undetermined ∧
    art291Elements.expected ⟨.undetermined, .undetermined, .established, .established⟩ =
        .undetermined ∧
    art291Elements.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art291Elements.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art291Elements.expected ⟨.negated, .undetermined, .established, .negated⟩ = .negated ∧
    art291Elements.expected ⟨.established, .negated, .undetermined, .established⟩ =
        .undetermined ∧
    art291Elements.expected ⟨.negated, .negated, .established, .undetermined⟩ = .negated ∧
    art291Elements.expected ⟨.established, .established, .undetermined, .undetermined⟩ =
        .undetermined := by
  decide

/-! ## 二、第291条处罚对象：仅对首要分子处刑 -/

@[legal_model] structure PublicPlaceTrafficDisorderSubjectFacts where
  /-- 第291条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 系首要分子。 -/
  isPrincipal : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art291PrincipalOnly :
    LegalModel (PublicPlaceTrafficDisorderSubjectFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 291 "1"
       "对首要分子，处五年以下有期徒刑、拘役或者管制。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 291 "1"
         "聚众扰乱车站、码头、民用航空站、商场、公园、影剧院、展览会、运动场或者其他公共场所秩序，聚众堵塞交通或者破坏交通秩序，抗拒、阻碍国家治安管理工作人员依法执行职务，情节严重的",
         .relatedProvision,
         "第291条前半句规定构成要件，后半句“对首要分子，处五年以下有期徒刑、拘役或者管制”限定本条处罚对象。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第291条构成要件成立且系首要分子的，为本条处罚对象（处五年以下有期徒刑、拘役或者管制）；构成要件不成立或者不是首要分子的，不属本条处罚对象。"
     scopeNote := "只核第291条规定的处罚对象：构成要件成立 ∧ 系首要分子；“首要分子”的认定与非首要分子是否受其他规范评价，由外部事实或外部规范核定。"
     externalFacts := ["第291条构成要件是否成立，是否系首要分子。"] },
   fun f => f.elementsEstablished.and f.isPrincipal⟩

theorem art291_principal_only_iff (f : PublicPlaceTrafficDisorderSubjectFacts) :
    art291PrincipalOnly.expected f = .established ↔
      f.elementsEstablished = .established ∧ f.isPrincipal = .established := by
  unfold art291PrincipalOnly
  simp only [FactStatus.and_eq_established_iff]

theorem art291_principal_only_negated_iff (f : PublicPlaceTrafficDisorderSubjectFacts) :
    art291PrincipalOnly.expected f = .negated ↔
      f.elementsEstablished = .negated ∨ f.isPrincipal = .negated := by
  unfold art291PrincipalOnly
  simp only [FactStatus.and_eq_negated_iff]

theorem art291_principal_only_edges :
    art291PrincipalOnly.expected ⟨.established, .established⟩ = .established ∧
    art291PrincipalOnly.expected ⟨.established, .negated⟩ = .negated ∧
    art291PrincipalOnly.expected ⟨.negated, .established⟩ = .negated ∧
    art291PrincipalOnly.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art291PrincipalOnly.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第291条有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure PublicPlaceTrafficDisorderFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art291FixedTermBounds :
    LegalModel (PublicPlaceTrafficDisorderFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 291 "1"
       "处五年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第291条五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第291条“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第291条首要分子有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art291_fixed_term_bounds_iff (f : PublicPlaceTrafficDisorderFixedTermFacts) :
    art291FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art291FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art291_fixed_term_bounds_negated_iff (f : PublicPlaceTrafficDisorderFixedTermFacts) :
    art291FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art291FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art291_fixed_term_bounds_edges :
    art291FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art291FixedTermBounds.expected ⟨6⟩ = .established ∧
    art291FixedTermBounds.expected ⟨60⟩ = .established ∧
    art291FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art291Elements.reading.source.provision.article.base,
        art291Elements.reading.source.provision.paragraph),
      (art291PrincipalOnly.reading.source.provision.article.base,
        art291PrincipalOnly.reading.source.provision.paragraph),
      (art291FixedTermBounds.reading.source.provision.article.base,
        art291FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(291, "1"), (291, "1"), (291, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art291FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对处罚对象模型内的辅助法源（同条第1款构成要件部分）。
example : art291PrincipalOnly.supporting.map
    (fun s => s.provision.article.base) = [291] := rfl

end CnLaw.Semantics.CriminalPublicPlaceTrafficDisorder
