import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Source.SentenceAddress
import CnLaw.Kernel.Source.Index

namespace AviationAuthoredAddressFixture
open CnLaw CnLaw.Syntax CnLaw.LegalModel CnLaw.LawSource
edition_family for registered "fixture.cn.ccar121" titled "CCAR-121 verified excerpts" where
  enacted ("initial", 20240413)

-- Real excerpts, not an assertion of the entire legal rule.
formalized_article excerpts retained_from .enactedinitial where
  | S scope source "121.3" "b" ({ conclusion := "Source position only.", scopeNote := "Excerpt.", value := some () })
    | NOUN source "b[1].1"
      | NOUN "对于适用于本条(a)款规定的航空运营人，"
    | VERB "在本规则中称之为大型飞机公共航空运输承运人。"
  | S citing source "121.21" "a" ({ conclusion := "Source citation only.", scopeNote := "Excerpt.", value := some () })
    | NOUN "大型飞机公共航空运输承运人"
    | VERB "实施本规则第121.3条规定的运行，应当向其主运行基地所在地的民航地区管理局申请颁发运行合格证及其运行规范。"

#guard (editionFamily.reference? .enactedinitial).any fun edition =>
  (excerpts.reviewProjection.get.findSource? edition (.dotted 121 "3") "b[1].1").any
      (·.quotation == "对于适用于本条(a)款规定的航空运营人，") &&
  (excerpts.reviewProjection.get.findSource? edition (.dotted 121 "21") "a[1]").any
      (·.provision.article == .dotted 121 "21") &&
  (excerpts.reviewProjection.get.findSource? {edition with instrument := "fixture.us.14cfr121"} (.dotted 121 "3") "").isNone &&
  (excerpts.reviewProjection.get.findSource? edition (.dotted 121 "10") "").isNone

end AviationAuthoredAddressFixture

namespace RelativeRenumberFixture
open CnLaw CnLaw.Syntax CnLaw.LegalModel CnLaw.LawSource
edition_family for registered "fixture.relative-renumber" titled "Synthetic legal numbering" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)

-- Synthetic renumbering is not a claimed CCAR amendment.
formalized_article retained retained_from .enactedinitial
  source "121.3" retained_from .enactedinitial through .enactedinitial
  source "121.09" retained_from .amendedlater where
  | S words source "b"
    | NOUN source "b[1].1"
      | NOUN "actor" => model marker : String := "stable" => { explanation := "Stable meaning." }
    | VERB "acts"
#guard (editionFamily.reference? .enactedinitial).any fun edition =>
  (retained.reviewProjection.get.findSource? edition (.dotted 121 "3") "b[1].1").any (·.quotation == "actor") &&
  (retained.reviewProjection.get.findSource? edition (.dotted 121 "09") "b[1].1").isNone
#guard (editionFamily.reference? .amendedlater).any fun edition =>
  (retained.reviewProjection.get.findSource? edition (.dotted 121 "09") "b[1].1").any (·.quotation == "actor") &&
  (retained.reviewProjection.get.findSource? edition (.dotted 121 "9") "b[1].1").isNone &&
  (retained.reviewProjection.get.findSource? edition (.dotted 121 "3") "b[1].1").isNone

formalized_article explicitWrong retained_from .enactedinitial source "121.09" where
  | S wordsWrong source "b" ({ conclusion := "Wrong label control.", scopeNote := "Synthetic.", value := some () })
    | NOUN source "121.9" "b[1].1"
      | NOUN "actor"
    | VERB "acts"
#guard (wordsWrong.readingAt .enactedinitial).isNone &&
  (wordsWrong.modelAt .enactedinitial).isNone &&
  (wordsWrong.queryAt .enactedinitial).isNone
#guard explicitWrong.reviewProjection.get.sentences.isEmpty
#guard (editionFamily.reference? .enactedinitial).any fun edition =>
  (explicitWrong.reviewProjection.get.findSource? edition (.dotted 121 "09") "b[1].1").isNone

formalized_article wrongParagraph retained_from .enactedinitial source "121.09" where
  | S wrongParagraphWords source "b" ({ conclusion := "Wrong paragraph control.", scopeNote := "Synthetic.", value := some () })
    | NOUN source "a[1].1"
      | NOUN "actor"
    | VERB "acts"
#guard (wrongParagraphWords.readingAt .enactedinitial).isNone &&
  (wrongParagraphWords.modelAt .enactedinitial).isNone &&
  (wrongParagraphWords.queryAt .enactedinitial).isNone
#guard wrongParagraph.reviewProjection.get.sentences.isEmpty

formalized_article insertedLabel retained_from .enactedinitial source "17_2" where
  | S insertedWords source "a" ({ conclusion := "Printed identity.", scopeNote := "Synthetic.", value := some () })
    | NOUN source "17_2" "a[1].1"
      | NOUN "actor"
    | VERB "acts"
#guard (editionFamily.reference? .enactedinitial).any fun edition =>
  (insertedLabel.reviewProjection.get.findSource? edition (.inserted 17 2) "a[1].1").any (·.quotation == "actor") &&
  (insertedLabel.reviewProjection.get.findSource? edition (.ordinary 17) "a[1].1").isNone
#guard ArticleId.parseKey? "121.370a" == some (.dotted 121 "370a")
#guard ArticleId.parseKey? "121.370" != ArticleId.parseKey? "121.370a"
#guard ArticleId.parseKey? "121.370a2" == none
end RelativeRenumberFixture

/-!
Sparse printed addresses, not a formalization of either aviation regulation.
CN source: https://xxgk.mot.gov.cn/2020/gz/202404/t20240416_4128400.html
US source: https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-121
The fixtures contain only verified excerpts and use fixture-local instrument keys.
Do not treat an excerpt projection as a complete provision or operative norm.
-/
namespace AviationPrintedAddressFixture
open CnLaw CnLaw.Syntax CnLaw.LawSource

private def cn : Edition.Reference := ⟨"fixture.cn.ccar121","2024-04-13"⟩
private def us : Edition.Reference := ⟨"fixture.us.14cfr121","2026-12-27-observed"⟩
private def a3 : ArticleId := .dotted 121 "3"
private def a9 : ArticleId := .dotted 121 "9"
private def a10 : ArticleId := .dotted 121 "10"
private def a11 : ArticleId := .dotted 121 "11"
private def a20 : ArticleId := .dotted 121 "20"
private def a21 : ArticleId := .dotted 121 "21"
private def a153 : ArticleId := .dotted 121 "153"
private def a155 : ArticleId := .dotted 121 "155"
private def a157 : ArticleId := .dotted 121 "157"

private def cnOrder : ArticleSpan := ⟨cn.key,"CCAR-121 A/B boundary",
  [(a9,.inForce),(a11,.inForce),(a20,.inForce),(a21,.inForce)]⟩
private def usOrder : ArticleSpan := ⟨us.key,"Part 121 subpart H excerpt",
  [(a153,.inForce),(a155,.reserved),(a157,.inForce)]⟩
private def cnEvidence := some (cn.key, "CCAR-121 A/B boundary", [a9,a11,a20,a21])
private def usEvidence := some (us.key, "Part 121 subpart H excerpt", [a153,a155,a157])
#guard cnOrder.status? a10 == none
#guard cnOrder.previous? cnEvidence a11 == some a9
#guard cnOrder.previous? cnEvidence a20 == some a11
#guard cnOrder.previous? cnEvidence a10 == none
#guard usOrder.status? a155 == some .reserved
#guard usOrder.previous? usEvidence a157 == some a155
#guard usOrder.previous? usEvidence a157 true == some a153
#guard usOrder.previous? cnEvidence a157 == none
#guard a10.key == "121.10" && a10 != .dotted 121 "1"
private def reserved : Sec :=
  { id := "121.155", lawId := us.instrument,
    articleNo := 121, articleSuffix := a155.extension, status := .reserved, subs := []}
#guard reserved.has "" && !reserved.live "" && reserved.articleId == a155

private def cnTarget : SourceText := SourceText.inEdition cn a3 "b"
  "对于适用于本条(a)款规定的航空运营人，在本规则中称之为大型飞机公共航空运输承运人。"
private def cnCiting : SourceText := SourceText.inEdition cn a21 "a"
  "大型飞机公共航空运输承运人实施本规则第121.3条规定的运行，应当向其主运行基地所在地的民航地区管理局申请颁发运行合格证及其运行规范。"
private def row (source : SourceText) : SentenceProjection :=
  { key := .num (.str `source source.provision.referenceKey) 1, source,
    tree := Tree.phrase .sentence (Tree.word source.quotation) [],
    fieldUses := [], legacyDeclarationKey := .anonymous }
private def excerpt : ArticleProjection := ⟨[row cnTarget,row cnCiting]⟩
-- The actual same-instrument citation identifies the article, not a decimal,
-- an invented missing row, a foreign instrument, or a different edition.
#guard (excerpt.findSource? cn a21 "a[1]").any (·.quotation == cnCiting.quotation)
#guard (excerpt.findSource? cn a3 "").any fun source =>
  source.provision.law == .registered cn.instrument &&
  source.provision.edition == cn.key && source.provision.article == a3 &&
  source.provision.paragraph == ""
#guard (excerpt.findSource? cn a10 "").isNone
#guard (excerpt.findSource? us a3 "").isNone
#guard (excerpt.findSource? {cn with key := "different-edition"} a3 "").isNone
#guard (excerpt.prepareSourceLookup? cn a21).any fun lookup =>
  (lookup.findSource? "a[1]").any (·.quotation == cnCiting.quotation) &&
  (lookup.findSource? "a[2]").isNone
#guard (excerpt.prepareSourceLookup? us a21).any fun lookup =>
  (lookup.findSource? "a[1]").isNone
end AviationPrintedAddressFixture
