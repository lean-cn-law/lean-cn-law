import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.StateInstitution
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article119
  retained_from .enacted1982
  source 119
  where
  | S culturalAutonomy source "1"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "民族自治地方" => model agencyArea := autonomousAreas.place
        | PART "的" .case
      | NOUN "自治机关" => model agency := autonomousComposition.autonomyOrganRole
    | VERB model managementKind : NKind := .power
      | ADV "自主地" .advmod
      | VERB "管理" => model manage : ObjectId := ⟨"cn.constitution.art119.manage"⟩
      | NOUN .obj
        | NOUN .adjunction .nmod
          | NOUN "本地方"
          | PART "的"
        | NOUN .compound
          | NOUN "教育" => model education : ObjectId := ⟨"cn.constitution.art119.education"⟩
          | PUNCT "、"
          | NOUN "科学" .conj => model science : ObjectId := ⟨"cn.constitution.art119.science"⟩
          | PUNCT "、"
          | NOUN "文化" .conj => model culture : ObjectId := ⟨"cn.constitution.art119.culture"⟩
          | PUNCT "、"
          | NOUN "卫生" .conj => model health : ObjectId := ⟨"cn.constitution.art119.health"⟩
          | PUNCT "、"
          | NOUN "体育" .conj => model sport : ObjectId := ⟨"cn.constitution.art119.sport"⟩
        | NOUN "事业" => model undertaking : ObjectId := ⟨"cn.constitution.art119.undertaking"⟩
    | PUNCT "，"
    | VERB .conj model heritageKind : NKind := .procedure
      | VERB
        | VERB "保护" => model protect : ObjectId := ⟨"cn.constitution.art119.protectHeritage"⟩
        | CCONJ "和"
        | VERB "整理" .conj => model arrange : ObjectId := ⟨"cn.constitution.art119.arrangeHeritage"⟩
      | NOUN .obj
        | NOUN "民族的" .nmod
        | NOUN "文化遗产" => model heritage : ObjectId := ⟨"cn.constitution.art119.heritage"⟩
    | PUNCT "，"
    | VERB .conj model developmentKind : NKind := .procedure
      | VERB
        | VERB "发展" => model develop : ObjectId := ⟨"cn.constitution.art119.developCulture"⟩
        | CCONJ "和"
        | VERB "繁荣" .conj => model flourish : ObjectId := ⟨"cn.constitution.art119.flourishCulture"⟩
      | NOUN "民族文化" .obj => model ethnicCulture : ObjectId := ⟨"cn.constitution.art119.ethnicCulture"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«119-AutonomousCulture»
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
#guard (checkedSites [article119] article119).any fun rows => rows.length == 6 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6
CNLAW-END-TESTS -/
