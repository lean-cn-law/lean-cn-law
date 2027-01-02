import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Source.SentenceAddress
import CnLaw.Kernel.Syntax.Tree.Locations
import CnLaw.Kernel.Source.Index

namespace AviationAuthoredAddressFixture
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.LawSource
edition_family for registered "fixture.cn.ccar121" titled "CCAR-121 verified excerpts" where
  enacted ("initial", 20240413)

-- Real excerpts, not an assertion of the entire legal rule.
formalized_article excerpts retained_from .enactedinitial where
  | S scope source "121.3" "b" ({ conclusion := "Source position only.", scopeNote := "Excerpt." })
    | NOUN source "b[1].1"
      | NOUN "对于适用于本条(a)款规定的航空运营人，"
    | VERB "在本规则中称之为大型飞机公共航空运输承运人。"
  | S citing source "121.21" "a" ({ conclusion := "Source citation only.", scopeNote := "Excerpt." })
    | NOUN "大型飞机公共航空运输承运人"
    | VERB "实施本规则第121.3条规定的运行，应当向其主运行基地所在地的民航地区管理局申请颁发运行合格证及其运行规范。"

private def pin (key : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (number,paragraph,path,text) ←
    if key == excerpts.key `scope then
      some (ArticleId.dotted 121 "3","b",2,"对于适用于本条(a)款规定的航空运营人，在本规则中称之为大型飞机公共航空运输承运人。")
    else if key == excerpts.key `citing then
      some (ArticleId.dotted 121 "21","a",1,"大型飞机公共航空运输承运人实施本规则第121.3条规定的运行，应当向其主运行基地所在地的民航地区管理局申请颁发运行合格证及其运行规范。")
    else none
  return ⟨key,⟨"aviation-fixture","excerpt-digest",number,[path]⟩,.paragraph paragraph,
    SourceText.inEdition ref number paragraph text⟩

private def db := (registry editionFamily.reference? (fun key ref => do
  guard (editionFamily.reference? .enactedinitial == some ref)
  pin key .enactedinitial) pin [excerpts]).toOption

private def findSource (edition : Edition.Reference) (article : ArticleId) (address : ArticlePosition) :
    Option SourceText := do
  let archive ← db
  let [key] := [excerpts.key `scope,excerpts.key `citing].filter (fun key =>
    (pin key .enactedinitial).any (fun site =>
      site.position.article == article && site.source.provision.law == .registered edition.instrument &&
      site.source.provision.edition == edition.key)) | none
  let selected ← (select archive key (.unique .enactedinitial edition)).toOption
  let locations ← selected.locations.toOption
  locations.source? address

#guard (editionFamily.reference? .enactedinitial).any fun edition =>
  (findSource edition (.dotted 121 "3") (.sentence "b" 1 [1])).any
    (·.quotation == "对于适用于本条(a)款规定的航空运营人，") &&
  (findSource edition (.dotted 121 "21") (.sentence "a" 1 [])).any
    (·.provision.article == .dotted 121 "21") &&
  (findSource {edition with instrument := "fixture.us.14cfr121"} (.dotted 121 "3") (.sentence "b" 1 [1])).isNone &&
  (findSource edition (.dotted 121 "10") (.sentence "b" 1 [1])).isNone

end AviationAuthoredAddressFixture

namespace RelativeRenumberFixture
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.LawSource
edition_family for registered "fixture.relative-renumber" titled "Synthetic legal numbering" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)

-- Synthetic renumbering is not a claimed CCAR amendment.
formalized_article retained retained_from .enactedinitial
  source "121.3" retained_from .enactedinitial through .enactedinitial
  source "121.09" retained_from .amendedlater where
  | S words source "b"
    | NOUN source "b[1].1"
      | NOUN "actor" => model marker : ObjectId := ⟨"stable"⟩ => { explanation := "Stable meaning." }
    | VERB "acts"
private def editions := [Edition.enactedinitial,.amendedlater]
private def selectedPin (a : Static.Article Edition Label Bindings) (owner : Lean.Name)
    (number : ArticleId) (paragraph : String) (text : String)
    (key : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  guard (key == a.key owner)
  return ⟨key,⟨"aviation-fixture","relative-number-digest",number,[1]⟩,.paragraph paragraph,
    SourceText.inEdition ref number paragraph text⟩

private def archiveFor (a : Static.Article Edition Label Bindings)
    (pin : ProvisionId → Edition → Option Site) : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun key ref => do
    let e ← editions.find? (fun e => editionFamily.reference? e == some ref)
    pin key e) pin [a]).toOption

private def retainedPin (key : ProvisionId) (e : Edition) :=
  selectedPin retained `words
    (if e == .enactedinitial then .dotted 121 "3" else .dotted 121 "09") "b" "actoracts" key e

private def retainedSource (e : Edition) (article : ArticleId) (address : ArticlePosition) :
    Option SourceText := do
  let db ← archiveFor retained retainedPin
  let selected ← (db.atEdition (retained.key `words) e).toOption
  guard (selected.record.site.position.article == article)
  let locations ← selected.locations.toOption
  locations.source? address

#guard (retainedSource .enactedinitial (.dotted 121 "3") (.sentence "b" 1 [1])).any (·.quotation == "actor") &&
  (retainedSource .enactedinitial (.dotted 121 "09") (.sentence "b" 1 [1])).isNone
#guard (retainedSource .amendedlater (.dotted 121 "09") (.sentence "b" 1 [1])).any (·.quotation == "actor") &&
  (retainedSource .amendedlater (.dotted 121 "9") (.sentence "b" 1 [1])).isNone &&
  (retainedSource .amendedlater (.dotted 121 "3") (.sentence "b" 1 [1])).isNone

formalized_article explicitWrong retained_from .enactedinitial source "121.09" where
  | S wordsWrong source "b" ({ conclusion := "Wrong label control.", scopeNote := "Synthetic." })
    | NOUN source "b[1].1"
      | NOUN "actor"
    | VERB "acts"
private def wrongNumberPin :=
  selectedPin explicitWrong `wordsWrong (.dotted 121 "9") "b" "actoracts"
private def wrongNumberDB := archiveFor explicitWrong wrongNumberPin
#guard wrongNumberDB.any fun db =>
  (db.atEdition (explicitWrong.key `wordsWrong) .enactedinitial).toOption.isNone
#guard wrongNumberDB.any fun db =>
  (editionFamily.reference? .enactedinitial).any fun ref =>
    (db.exactSource (.unique .enactedinitial ref)
      (SourceText.inEdition ref (.dotted 121 "9") "b" "actoracts")).toOption.isNone
#guard wrongNumberDB.any fun db =>
  (editionFamily.reference? .enactedinitial).any fun ref =>
    (db.exactSource (.unique .enactedinitial ref)
      (SourceText.inEdition ref (.dotted 121 "09") "b" "actoracts")).toOption.isNone

formalized_article wrongParagraph retained_from .enactedinitial source "121.09" where
  | S wrongParagraphWords source "b" ({ conclusion := "Wrong paragraph control.", scopeNote := "Synthetic." })
    | NOUN source "a[1].1"
      | NOUN "actor"
    | VERB "acts"
private def wrongParagraphPin :=
  selectedPin wrongParagraph `wrongParagraphWords (.dotted 121 "09") "b" "actoracts"
private def wrongParagraphDB := archiveFor wrongParagraph wrongParagraphPin
#guard wrongParagraphDB.any fun db =>
  (db.atEdition (wrongParagraph.key `wrongParagraphWords) .enactedinitial).toOption.all
    (fun selected => selected.locations.toOption.isNone)
#guard wrongParagraphDB.any fun db =>
  ((db.atEdition (wrongParagraph.key `wrongParagraphWords) .enactedinitial).toOption.bind
    (fun selected => selected.locations.toOption.bind (fun loc => loc.source? (.sentence "a" 1 [1])))).isNone

formalized_article insertedLabel retained_from .enactedinitial source "17_2" where
  | S insertedWords source "a" ({ conclusion := "Printed identity.", scopeNote := "Synthetic." })
    | NOUN source "a[1].1"
      | NOUN "actor"
    | VERB "acts"
private def insertedSource (number : ArticleId) : Option SourceText := do
  let db ← archiveFor insertedLabel
    (selectedPin insertedLabel `insertedWords (.inserted 17 2) "a" "actoracts")
  let s ← (db.atEdition (insertedLabel.key `insertedWords) .enactedinitial).toOption
  guard (s.record.site.position.article == number)
  let loc ← s.locations.toOption
  loc.source? (.sentence "a" 1 [1])
#guard (insertedSource (.inserted 17 2)).any (·.quotation == "actor") &&
  (insertedSource (.ordinary 17)).isNone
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
