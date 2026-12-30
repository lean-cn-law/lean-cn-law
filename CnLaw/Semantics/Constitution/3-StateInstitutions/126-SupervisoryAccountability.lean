import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.SupervisoryAccountability
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article126
  retained_from .amended2018
  where
  | S nationalAccountability source 126 "1"
    | PROPN "国家监察委员会" .nsubj => use_term establishment.nationalSupervisionTerm as national
    | VERB model duty : NKind := .duty
      | ADP .adjunction .obl
        | ADP "对" => model recipient : ArgumentStructure.ThetaRole := .recipient
        | NOUN .obl
          | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress
          | CCONJ "和"
          | PROPN "全国人民代表大会常务委员会" .conj => use_term standing.npcscTerm as standing
      | VERB "负责" => model responsibility := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.responsibility
    | PUNCT "。"
  | S localAccountability source 126 "1"
    | NOUN .nsubj
      , { description := "它的实际先行词。", syntaxRef := some `localAccountableCommission }
      | NOUN "地方各级监察委员会" => use_term establishment.localSupervisionTerm as localCommission
    | VERB model duty : NKind := .duty
      | ADP .adjunction .obl
        | ADP "对" => model recipient : ArgumentStructure.ThetaRole := .recipient
        | NOUN .obl
          | NOUN
            | VERB .adjunction .acl
              | VERB "产生" => model create : ObjectId := ⟨"cn.action.create"⟩
              | PRON "它" .obj =>
                  model antecedent : ReferentConstraint := (.sameFromSource `localAccountableCommission) =>
                    { explanation := "指本句承担负责义务的地方各级监察委员会。" }
              | PART "的" .mark
            | NOUN "国家权力机关" =>
                model authority := powerOrgans.organKind
          | CCONJ "和"
          | NOUN .conj
            | NOUN "上一级" .nmod => model upper : ObjectId := ⟨"cn.relation.immediateSuperiorLevel"⟩
            | NOUN "监察委员会" => use_term identity.supervisoryCommissionTerm as superior
      | VERB "负责" => model responsibility := nationalAccountability.responsibility
    | PUNCT "。"

end CnLaw.Semantics.Constitution.SupervisoryAccountability
