import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»

/-!
# 公民依法纳税的义务

税项、期间和法律规定由具体案件提供。本条不设税目、税率或罚则。
缴纳事实可独立记录，只有同一主体在该期间的该项税确有法律依据且适用，
才能结合相应缴纳证据认定履行。
-/

namespace CnLaw.Semantics.Constitution.TaxDuty

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.RuleOfLaw

formalized_article article56
  retained_from .enacted1982
  where
  | S taxation source 56 "1"  -- AI 层级原文：句子｜中华人民共和国公民有依照法律纳税的义务。
    model taxRule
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
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«056-TaxDuty»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.TaxDuty
private def sentences := article56.reviewProjection.get.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
open taxation

private def national56 := CnLawNational.N.Constitution.S001.i_124.rules
#guard (sentences.map (·.source.quotation)).eraseDups == national56.map (·.quote)
#guard national56.map (fun r => (r.kind,r.who,r.what)) ==
  (taxation.taxRule.effect.positions.map (fun position => (position.modality.value, "中华人民共和国公民", "依照法律纳税")))
#guard sentences.all fun row =>
  let parts := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  parts.contains ["中华人民共和国公民","有依照法律纳税的义务","。"] &&
  parts.contains ["中华人民共和国","公民"] &&
  parts.contains ["有","依照法律纳税的义务"] && parts.contains ["依照法律纳税的","义务"] &&
  parts.contains ["依照法律纳税","的"] && parts.contains ["依照法律","纳税"] &&
  parts.contains ["依照","法律"]

private def payer : ObjectId := ⟨"payer"⟩
private def levy : ObjectId := ⟨"tax"⟩
private def year : ObjectId := ⟨"period"⟩
private def basis56 : ObjectId := ⟨"article"⟩
private def other56 : ObjectId := ⟨"other"⟩
private def action56 : ObjectId := ⟨"cn.constitution.art56.payTax"⟩
private def states56 : List FactStatus := [.established,.negated,.undetermined]
private def identity56 (s : FactStatus) (person period : ObjectId) (org : ObjectId) (group : ObjectId) :=
  if person == payer && period == year && org == GeneralPrinciple.stateNature.subject &&
    group == PrivateProperty.protectListedOwnership.citizen then s else .undetermined
private def authority56 (s : FactStatus) (l r t y : ObjectId) :=
  if (l,r,t,y) == (RuleOfLaw.constitutionalSupremacy.nationalLaw,basis56,levy,year)
  then s else .undetermined
private def case56 (p a t y r : ObjectId) (s : FactStatus)
    (person act tax period ref : ObjectId) :=
  if (person,act,tax,period,ref) == (p,a,t,y,r) then s else .undetermined
private def right56 := case56 payer action56 levy year basis56

-- The named case supplies external facts keyed by the actual law and
-- action in the generated source query. No author-owned taxAt wiring.
private def taxCase56 (person tax period provision : ObjectId) (scope : FactStatus)
    (identity authority : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (applicable paid : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :
    Except ConditionError (FactStatus × List (NKind × List (FactStatus × FactStatus × FactStatus))) :=
  let subject : QualifiedNominalEvidence := ⟨person, fun _ _ => .undetermined,
    fun p group org => identity p period org group⟩
  (taxRule.query.evaluate (NormativePerformanceCase.mk scope subject
    (fun frame basis => (authority basis.value provision tax period).and
      ((frame.predicate.map (fun act => applicable person act tax period provision)).getD .undetermined))
    (fun frame => (frame.predicate.map (fun act => paid person act tax period provision)).getD .undetermined))).map
    (fun (status, positions) => (status, positions.map fun (kind, reports) =>
      (kind, reports.map fun report =>
        (report.duty.and report.procedure,report.performance,report.fulfilled))))

#guard taxRule.effect.positions.any (fun position => position.contents.any (fun frame =>
  frame.predicate == some payTax && (frame.legalBasisBinding?).map (·.value) == some law))

-- 实际缴纳可查，不能反推法律依据、适用事实或公民身份。
#guard states56.all fun member => states56.all fun statute =>
  states56.all fun applicable => states56.all fun payment =>
    let due := (member.and statute).and applicable
    taxCase56 payer levy year basis56 .established (identity56 member)
      (authority56 statute) (right56 applicable) (right56 payment) |>.toOption |>.any (fun result => result == (member, [(.duty, [(due, payment, due.and payment)])]))

#guard [(other56,action56,levy,year,basis56),(payer,other56,levy,year,basis56),
  (payer,action56,other56,year,basis56),(payer,action56,levy,other56,basis56),
  (payer,action56,levy,year,other56)].all fun (p,a,t,y,r) =>
    let wrong := case56 p a t y r .established
    let right := right56 .established
    let query := taxCase56 payer levy year basis56 .established
      (identity56 .established) (authority56 .established)
    (query wrong right).toOption == some (.established, [(.duty, [(.undetermined,.established,.undetermined)])]) &&
    (query right wrong).toOption == some (.established, [(.duty, [(.established,.undetermined,.undetermined)])])
#guard (taxCase56 payer levy year basis56 .negated (identity56 .established)
    (authority56 .established) (right56 .established) (right56 .established)).toOption ==
  some (.negated, [(.duty, [(.negated,.established,.negated)])])
CNLAW-END-TESTS -/
