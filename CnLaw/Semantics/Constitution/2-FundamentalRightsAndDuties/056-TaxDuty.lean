import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 公民依法纳税的义务

税项、期间和法律规定由具体案件提供。本条不设税目、税率或罚则。
缴纳事实可独立记录，只有同一主体在该期间的该项税确有法律依据且适用，
才能结合相应缴纳证据认定履行。
-/

namespace CnLaw.Semantics.Constitution.TaxDuty
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article56
  retained_from .enacted1982
  where
  | S taxation source 56 "1"  -- AI 层级原文：句子｜中华人民共和国公民有依照法律纳税的义务。
    | NOUN .nsubj condition citizen  -- AI 层级原文：名词短语｜中华人民共和国公民
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "限定公民身份。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model citizen := protectListedOwnership.citizen =>
              { explanation := "本条的一般义务主体。" }
    | VERB  -- AI 层级原文：动词短语｜有依照法律纳税的义务
      | VERB "有" => model ascription : NormativeAscription := .ascribes => { explanation := "将义务归于公民。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜依照法律纳税的义务
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜依照法律纳税的
          | VERB  -- AI 层级原文：动词短语｜依照法律纳税
            | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜依照法律
              | ADP "依照" => model legalBasis : NormativeBasis := .sourceRequired => { explanation := "限定纳税所依据的规范。" }
              | NOUN "法律" .obl =>
                  use_term constitutionalSupremacy.nationalLawTerm as law =>
                    { explanation := "具体税项须有相应法律规定。" }
            | VERB "纳税" export_term payTaxTerm =>
                model payTax : ObjectId := ⟨"cn.constitution.art56.payTax"⟩ =>
                  { explanation := "按税项和期间核对缴纳行为。" }
          | PART "的", { explanation := "依法纳税整体限定义务内容。", value := .term taxation.payTax }
        | NOUN "义务" => model obligation : NKind := .duty => { explanation := "义务成立不证明已经缴纳。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.TaxDuty

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.AscribedConductEvidence
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.AscribedConductEvidence
open TaxDuty
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs article56).getD []
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
private def national56 := CnLawNational.N.Constitution.S001.i_124.rules
#guard (sentences.map (·.source.quotation)).eraseDups == national56.map (·.quote)
#guard History.supportedEditions.all fun e => taxNational e == some (national56.map fun r => (r.kind,r.who,r.what))
CNLAW-END-TESTS -/
