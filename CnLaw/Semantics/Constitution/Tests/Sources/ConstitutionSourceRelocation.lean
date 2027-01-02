-- @audit-tag source-lineage
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Kernel.Syntax.Tree.Continuity
import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

open CnLaw.Semantics.Constitution.Tests.Sources

open CnLaw CnLaw.LegalModel CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution


-- Address depth is independent of the names or number of legal subdivisions.
namespace NestedSourcePositions
open CnLaw.Syntax.Static

formalized_article nested retained_from .amended2018 source 7 where
  | S phrase source "1"
    | NOUN source "1[1].2"
      | NOUN source "1[1].2.3"
        | NOUN source "1[1].2.3.4"
          | NOUN source "1[1].2.3.4.5"
            | NOUN "甲"
    | PUNCT "。"

formalized_article skippedParent retained_from .amended2018 source 7 where
  | S phrase2 source "1"
    | NOUN source "1[1].2"
      | NOUN source "1[1].2.3.4"
        | NOUN "甲"
    | PUNCT "。"

formalized_article wrongBranch retained_from .amended2018 source 7 where
  | S phrase3 source "1"
    | NOUN source "1[1].2"
      | NOUN source "1[1].4.3"
        | NOUN "甲"
    | PUNCT "。"

private def checkSite (article : Article Edition Label Bindings) (owner : Lean.Name) : Option Bool := do
  let ref ← editionFamily.reference? .amended2018
  let key := article.key owner
  let pin : Site := ⟨key,⟨"fixture","digest",7,[1]⟩,.paragraph "1",
    LawSource.SourceText.inEdition ref 7 "1" "甲。"⟩
  let db ← (registry editionFamily.reference?
    (fun id r => if id == key && r == ref then some pin else none)
    (fun id e => if id == key && e == .amended2018 then some pin else none) [article]).toOption
  let actual ← (db.atEdition key .amended2018).toOption
  if let .error .wrongSource := actual.locations then
    let .error .wrongSource := actual.auditLocal | none
    return false
  let located ← actual.locations.toOption
  let _ ← actual.auditLocal.toOption
  guard ((located.source? (.sentence "1" 1 [2,3,4,5])).any (·.quotation == "甲") &&
    (located.source? (.sentence "1" 1 [2,4,5])).isNone)
  return true
#guard checkSite nested `phrase == some true
#guard checkSite skippedParent `phrase2 == some false
#guard checkSite wrongBranch `phrase3 == some false
-- The independent deep roster specifies both parent and leaf ranges.
-- Equal spelling cannot repair a different child path or sentence address.
formalized_article nestedRoster retained_from .amended2018 source 7 where
  | S roster source "1"
    | NOUN source "1[1].3"
      | NOUN source "1[1].3.5"
        | NOUN source "1[1].3.5.1"
          | NOUN "甲"
        | NOUN source "1[1].3.5.2"
          | NOUN "乙"
    | PUNCT "。"

private def numberedRoster : Option Bool := do
  let ref ← editionFamily.reference? .amended2018
  let key := nestedRoster.key `roster
  let site : Site := ⟨key,⟨"fixture","digest",7,[1]⟩,.paragraph "1",
    LawSource.SourceText.inEdition ref 7 "1" "甲乙。"⟩
  let db ← (registry editionFamily.reference?
    (fun id r => if id == key && r == ref then some site else none)
    (fun id e => if id == key && e == .amended2018 then some site else none) [nestedRoster]).toOption
  let actual ← (db.atEdition key .amended2018).toOption
  let expected : List (LawSource.ArticlePosition × Nat × Nat) :=
    [(.sentence "1" 1 [3],0,2),(.sentence "1" 1 [3,5],0,2),
     (.sentence "1" 1 [3,5,1],0,1),(.sentence "1" 1 [3,5,2],1,2)]
  let loc ← actual.locations.toOption
  return !(db.atEdition key .enacted1982).isOk &&
    (actual.auditNumberedRanges expected).isOk &&
    (loc.source? (.sentence "1" 1 [3,5,1])).any (·.quotation == "甲") &&
    (loc.source? (.sentence "1" 1 [3,5,2])).any (·.quotation == "乙") &&
    [(.sentence "1" 1 [3,7,2],1,2),(.sentence "2" 1 [3,5,2],1,2),
     (.sentence "1" 2 [3,5,2],1,2),(.sentence "1" 1 [3,5,2],0,1)].all
      (fun wrong => !(actual.auditNumberedRanges (expected.dropLast ++ [wrong])).isOk) &&
    !(actual.auditNumberedRanges expected.dropLast).isOk &&
    !(actual.auditNumberedRanges (expected ++ expected)).isOk

#guard numberedRoster == some true
end NestedSourcePositions

private def oldClause := "国家维护社会主义法制的统一和尊严。"
private def inserted := "中华人民共和国实行依法治国，建设社会主义法治国家。"
-- Minimal fixture for the compatibility string lookup.
private def sentenceIndex : CnLaw.LawSource.PrintedSentenceIndex :=
  ⟨"cn_01_001", [(.ordinary 5, [
    (oldClause, [(["1982-12-04", "1988-04-12", "1993-03-29"], "1"),
                 (["1999-03-15", "2004-03-14", "2018-03-11"], "2")]),
    (inserted, [(["1999-03-15", "2004-03-14", "2018-03-11"], "1")])
  ])]⟩

private def uniqueSentenceSource? := sentenceIndex.find?

private def source (edition : Edition) (quotation : String) :=
  (editionFamily.reference? edition).bind fun ref => uniqueSentenceSource? ref 5 quotation

#guard [Edition.enacted1982, .amended1988, .amended1993].all fun e =>
  (source e oldClause).any (·.provision.paragraph == "1") && (source e inserted).isNone
#guard [Edition.amended1999, .amended2004, .amended2018].all fun e =>
  (source e oldClause).any (·.provision.paragraph == "2") &&
  (source e inserted).any (·.provision.paragraph == "1")
#guard (uniqueSentenceSource? ⟨"another-law", "2018-03-11"⟩ 5 oldClause).isNone
#guard (uniqueSentenceSource? ⟨"cn_01_001", "2018-03-11"⟩ 5 (oldClause ++ "。")).isNone
#guard (uniqueSentenceSource? ⟨"cn_01_001", "2018-03-11"⟩ 3
  "国家行政机关、监察机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。").isNone

-- An ambiguous archive cannot acquire a default printed location by row order.
private def duplicate2018 := { sentenceIndex with rows := sentenceIndex.rows ++
    [(CnLaw.ArticleId.ordinary 5, [(oldClause, [(["2018-03-11"], "999")])])] }
#guard (duplicate2018.find? ⟨"cn_01_001", "2018-03-11"⟩ 5 oldClause).isNone

-- The author entry requires archive data, not a custom callback.
example : True := by
  fail_if_success
    let _index : CnLaw.LawSource.PrintedSentenceIndex :=
      fun ref article quote => some (CnLaw.LawSource.SourceText.inEdition ref article "999" quote)
  trivial

formalized_article relocationIndexFixture retained_from .enacted1982 source 5 where
  | S sameWords source "1" retained_from .enacted1982 through .amended1993
      source "2" retained_from .amended1999
    | NOUN "国家"
    | VERB "维护"
    | NOUN export_term fixtureLegalSystem
      | NOUN "社会主义"
      | NOUN "法制" =>
          model value : CnLaw.Objects.ObjectId := ⟨"unchanged-type-value"⟩ =>
            { explanation := "定位回归，不产生新的法律解释。" }
    | PART "的"
    | NOUN "统一"
    | CCONJ "和"
    | NOUN "尊严"
    | PUNCT "。"

formalized_article renumberedFixture retained_from .enacted1982
  source 5 retained_from .enacted1982 through .amended2004
  source 6 retained_from .amended2018 where
  | S renumberedWords source "1" retained_from .enacted1982 through .amended2004
      source "3" retained_from .amended2018
    | NOUN "国家"
    | VERB "维护"
    | NOUN export_term renumberedTerm
      | NOUN "社会主义"
      | NOUN "法制" =>
          model value : CnLaw.Objects.ObjectId := ⟨"unchanged-type-value"⟩ =>
            { explanation := "定位回归，不产生新的法律解释。" }
    | PART "的"
    | NOUN "统一"
    | CCONJ "和"
    | NOUN "尊严"
    | PUNCT "。"

formalized_article secondOrigin retained_from .enacted1982 through .amended1993 where
  | S secondSentence source 7 "1"
    | NOUN "甲" =>
        model label : CnLaw.Objects.ObjectId := ⟨"甲"⟩ =>
          { explanation := "合并测试的另一个来源。" }
    | PUNCT "。"

formalized_article successorFixture retained_from .amended1999 through .amended2004 where
  | S successorSentence source 8 "1"
    | NOUN "甲" =>
        model label : CnLaw.Objects.ObjectId := ⟨"甲"⟩ =>
          { explanation := "测试中沿用旧树的值。" }
    | PUNCT "。"


private abbrev Input := Article Edition Label Bindings
private def same := relocationIndexFixture.key `sameWords
private def moved := renumberedFixture.key `renumberedWords
private def second := secondOrigin.key `secondSentence
private def successor := successorFixture.key `successorSentence

private def pin (id : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let atSite := fun (n : ArticleId) (i : Nat) (words : String) =>
    (⟨id,⟨"fixture","digest",n,[i]⟩,.paragraph (toString i),
      LawSource.SourceText.inEdition ref n (toString i) words⟩ : Site)
  if id == same then
    let row ← sentenceIndex.find? ref 5 oldClause
    return atSite 5 (← row.provision.paragraph.toNat?) oldClause
  if id == moved then
    if e == .amended2018 then return atSite 6 3 oldClause
    return atSite 5 1 oldClause
  if id == second && [.enacted1982,.amended1988,.amended1993].contains e then return atSite 7 1 "甲。"
  if id == successor && [.amended1999,.amended2004].contains e then return atSite 8 1 "甲。"
  none

private def archive (articles : List Input) (declared : ProvisionId → Edition → Option Site := pin) : Option (Registry Edition) := do
  let corpus := fun id ref => do
    let e ← HistoricalCorpus.supportedEditions.find? (fun e => editionFamily.reference? e == some ref)
    pin id e
  (registry editionFamily.reference? corpus declared articles).toOption

private def checks : Option Bool := do
  let inputs := [relocationIndexFixture,renumberedFixture,secondOrigin,successorFixture]
  let db ← archive inputs
  for a in inputs do let _ ← (a.auditHistory db).toOption; pure ()
  for e in HistoricalCorpus.supportedEditions do
    for (id,owner,term) in [(same,`sameWords,`fixtureLegalSystem),(moved,`renumberedWords,`renumberedTerm)] do
      let s ← (db.atEdition id e).toOption
      let site ← pin id e
      let index := s.record.tree.index
      guard (s.record.site == site && index.text == oldClause)
      let t ← (s.term (owner ++ term)).toOption
      let value ← (query s (owner ++ `value)).toOption
      guard (t.spelling == "社会主义法制" && value.cursor.identity == some ⟨"unchanged-type-value"⟩)
      let location ← s.locations.toOption
      let p ← site.source.provision.paragraph.toNat?
      guard ((location.source? (.sentence (toString p) 1 [])).any (·.quotation == oldClause))
    for id in [second,successor] do
      guard ((db.atEdition id e).isOk == (pin id e).isSome)
  let early ← (db.atEdition moved .enacted1982).toOption
  let late ← (db.atEdition moved .amended2018).toOption
  let transition ← early.compareFragment late [] []
  guard (transition.sameWording && transition.sameShape && !transition.contextChanged &&
    transition.priorSource.provision.article == 5 && transition.nextSource.provision.article == 6)
  guard ((early.compareFragment early [] []).isNone &&
    (archive [renumberedFixture,renumberedFixture]).isNone)
  for (e,wrong) in [(Edition.enacted1982,same),(.amended2018,moved)] do
    let bad ← archive inputs (fun id edition => do
      let s ← pin id edition
      if edition != e || id != wrong then return s
      let ref ← editionFamily.reference? edition
      return {s with
        position := {s.position with article := 5, path := [2]},
        address := .paragraph "2", source := LawSource.SourceText.inEdition ref 5 "2" oldClause})
    guard (!(bad.atEdition wrong e).isOk)
  return true
#guard checks == some true

/-- A second declaration at the same cut, an incorrect article, an
incorrect transition time or a different original number all fail even
if the independent archive contains identical characters. -/
private def checkNumbers : Option Bool := do
  let [s] := renumberedFixture.sentences | none
  let first := Interval.ofBounds renumberedFixture.domain (some .enacted1982) (some .amended2004)
  let last := Interval.ofBounds renumberedFixture.domain (some .amended2018) none
  let early := Interval.ofBounds renumberedFixture.domain (some .amended2004) none
  let all := Interval.ofBounds renumberedFixture.domain (some .enacted1982) none
  let candidates : List (List (Interval × ArticleId)) :=
    [[(all,5)],[(first,5),(last,6),(last,6)],[(first,5),(last,7)],[(first,5),(early,6)],[(first,4),(last,6)]]
  for numbers in candidates do
    let altered := {renumberedFixture with sentences := [{s with numbers}]}
    let db ← archive [altered]
    guard (!(altered.auditHistory db).isOk)
  let missing ← archive [secondOrigin]
  let old ← pin moved .enacted1982
  let late ← pin moved .amended2018
  let root : Fragment := ⟨moved,[]⟩
  let db ← archive [renumberedFixture]
  return !db.checkFragments .enacted1982 .amended2018 (some [old]) (some [late]) [] &&
    !db.checkFragments .enacted1982 .enacted1982 (some [old]) (some [old]) [.retained root root] &&
    !missing.checkFragments .enacted1982 .amended2018 (some []) (some [late]) [.inserted root]
#guard checkNumbers == some true

private def lineageChecks : Option Bool := do
  let db ← archive [renumberedFixture,relocationIndexFixture,secondOrigin,successorFixture]
  let prior ← pin moved .enacted1982
  let next ← pin moved .amended2018
  let other ← pin same .amended2018
  let separate ← pin second .enacted1982
  let pair := db.checkFragments .enacted1982 .amended2018
  let both := pair (some [prior]) (some [next])
  let m : Fragment := ⟨moved,[]⟩
  let d : Fragment := ⟨same,[]⟩
  let old : Fragment := ⟨second,[]⟩
  let retained := Lineage.retained m m
  guard (both [retained] && !both [] && !both [retained,.inserted m] &&
    !both [retained,.removed m] &&
    !pair (some [next]) (some [prior]) [retained] &&
    !pair (some [prior,prior]) (some [next]) [retained] &&
    !both [.retained d m] && !both [.retained m d] && !both [.retained ⟨moved,[99]⟩ m])
  let join := pair (some [prior,separate]) (some [next])
  let divide := pair (some [prior]) (some [next,other])
  guard (join [.merged m old m] && divide [.split m m d] &&
    !join [retained] && !divide [retained] && !join [.merged m m m] && !divide [.split m m m])
  guard (pair (some []) (some [next]) [.inserted m] && pair (some [prior]) (some []) [.removed m] &&
    !pair none (some [next]) [.inserted m] && !pair (some [prior]) none [.removed m] &&
    !pair (some [prior]) (some []) [] && !pair (some []) (some [next]) [])
  let p := fun i => (⟨moved,[i]⟩ : Fragment)
  let mixed : List (Lineage Fragment) := [.merged (p 0) (p 1) (p 0),.split (p 2) (p 1) (p 2)] ++
    [3,4,5,6,7].map fun i => Lineage.retained (p i) (p i)
  guard (both mixed && !both mixed.tail && !both (retained :: mixed))
  let left ← pin second .amended1993
  let right ← pin successor .amended1999
  let boundary := fun (reg : Registry Edition) =>
    reg.checkFragments .amended1993 .amended1999 (some [left]) (some [right])
  let absent ← archive [secondOrigin]
  let link := Lineage.retained old (⟨successor,[]⟩ : Fragment)
  return boundary db [link] && !boundary db [] && !boundary absent [link]
#guard lineageChecks == some true

private def reattach (parent : Bool) : Input :=
  let scope := Interval.ofBounds renumberedFixture.domain (some .amended2018) none
  { renumberedFixture with sentences := renumberedFixture.sentences.map fun s =>
    { s with rows := s.rows.map fun entry =>
      let selected := if parent then !entry.row.exports.isEmpty else entry.row.shape == .token "尊严"
      if selected then {entry with labels := [(scope,{entry.row.grammar with dependency := some .conj})]}
      else entry } }

private def contexts : Option Bool := do
  let prior ← pin moved .enacted1982
  let next ← pin moved .amended2018
  let m : Fragment := ⟨moved,[]⟩
  for input in [renumberedFixture,reattach true,reattach false] do
    let db ← archive [input]
    let earlier ← (db.atEdition moved .enacted1982).toOption
    let later ← (db.atEdition moved .amended2018).toOption
    let pair := db.checkFragments .enacted1982 .amended2018 (some [prior]) (some [next])
    let change ← earlier.compareFragment later [] []
    guard (pair [.retained m m] == change.sameShape && pair [.revised m m] && change.sameWording)
    for i in [0,1] do
      let item ← earlier.compareFragment later [2,i] [2,i]
      guard (item.sameWording && item.sameShape && item.contextChanged != change.sameShape)
  return true
#guard contexts == some true

namespace MixedInTree
formalized_article leftA retained_from .amended1993 through .amended1993 where
  | S firstPart source 7 "1"
    | NOUN "甲" =>
        model label : CnLaw.Objects.ObjectId := ⟨"甲"⟩ =>
          { explanation := "第一项。" }
    | NOUN "乙"
    | PUNCT "。"

formalized_article leftB retained_from .amended1993 through .amended1993 where
  | S secondPart source 8 "1"
    | NOUN "丙" =>
        model label : CnLaw.Objects.ObjectId := ⟨"丙"⟩ =>
          { explanation := "另一个来源。" }
    | PUNCT "。"

formalized_article rightA retained_from .amended1999 through .amended1999 where
  | S firstResult source 9 "1"
    | NOUN "甲丙" =>
        model label : CnLaw.Objects.ObjectId := ⟨"甲丙"⟩ =>
          { explanation := "合并结果。" }
    | NOUN "乙"
    | PUNCT "。"

formalized_article rightB retained_from .amended1999 through .amended1999 where
  | S secondResult source 10 "1"
    | NOUN "乙" =>
        model label : CnLaw.Objects.ObjectId := ⟨"乙"⟩ =>
          { explanation := "拆分结果。" }
    | PUNCT "。"

private def check : Option Bool := do
  let first ← editionFamily.reference? .amended1993
  let last ← editionFamily.reference? .amended1999
  let site := fun id ref n quote =>
    (⟨id,⟨"test","digest",n,[1]⟩,.paragraph "1",
     LawSource.SourceText.inEdition ref n "1" quote⟩ : Site)
  let a := leftA.key `firstPart
  let b := leftB.key `secondPart
  let c := rightA.key `firstResult
  let d := rightB.key `secondResult
  let old := [site a first 7 "甲乙。",site b first 8 "丙。"]
  let new := [site c last 9 "甲丙乙。",site d last 10 "乙。"]
  let corpus := fun id ref =>
    (if ref == first then old else if ref == last then new else []).find? (·.identity == id)
  let db ← (registry editionFamily.reference? corpus
    (fun id e => (editionFamily.reference? e).bind (corpus id)) [leftA,leftB,rightA,rightB]).toOption
  let marks := fun id ref (items : List BranchMark) => items.map (fun m => (id,ref,m))
  let prior := marks a last [⟨`combine,.merged,[0]⟩,⟨`divide,.split,[1]⟩,⟨`stopA,.retained,[2]⟩] ++
    marks b last [⟨`combine,.merged,[0]⟩,⟨`stopB,.retained,[1]⟩]
  let left := marks c first [⟨`combine,.merged,[0]⟩,⟨`divide,.split,[1]⟩,⟨`stopA,.retained,[2]⟩]
  let right := marks d first [⟨`divide,.split,[0]⟩,⟨`stopB,.retained,[1]⟩]
  let result := fun ms =>
    db.markedFragments .amended1993 .amended1999 (some old) (some new) prior (left ++ ms)
  return (result right).any (·.length == 4) && (result right.tail).isNone &&
    (result (right ++ right)).isNone &&
    (result (right.map fun (k,r,m) => (k,r,{m with change := .merged}))).isNone &&
    (result (right.map fun (k,_,m) => (k,last,m))).isNone
#guard check == some true
end MixedInTree

namespace SentenceSourceCoordinates
open CnLaw.Semantics.Constitution.EthnicRelations

private def coordinates : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [article4]).toOption
  let selected ← (db.atEdition (article4.key `protectionAndRelations) .amended2018).toOption
  let positions ← selected.locations.toOption
  let address ← LawSource.ArticlePosition.parse? "1[2]"
  let actual ← positions.source? address
  guard (actual.quotation.startsWith "国家保障各少数民族的合法的权利和利益" &&
    selected.record.site.source.provision.paragraph == "1" &&
    ((LawSource.ArticlePosition.parse? "1.2").bind positions.source?).isNone)
  let first :: other :: rest := article4.sentences | none
  let duplicate := {article4 with sentences := first :: {other with owner := first.owner} :: rest}
  return !(HistoricalCorpus.registryFor [duplicate]).isOk
#guard coordinates == some true

end SentenceSourceCoordinates
