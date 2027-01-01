-- @audit-tag item-addresses
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Kernel.Syntax.Tree.Locations
import CnLaw.Kernel.Source.PrintedItem
import CnLawNormVerify.RetainedConstructorEvidence
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«063-CongressRemoval»
import CnLawNational.S.Constitution.S001
import CnLawNational.N.Constitution.S001.Part002

open CnLaw CnLaw.LawSource CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def database := registryFor [GeneralPrinciple.article2,article62,article63]
private def extracted62 := CnLawNational.N.Constitution.S001.i_134.rules
private def powers62 : List SourceText :=
  extracted62.zipIdx.map fun (r,i) =>
    SourceText.inEdition ⟨"cn_01_001","2018-03-11"⟩ 62 s!"1.{i+1}" r.quote

/-- Verified coordinates and exact item text from the two single-sentence
articles, including the inserted items and the subsequent renumbering. -/
private def itemRows (article : Article Edition Label Bindings) (owner field : Lean.Name)
    (oldCount : Nat) : Option (List (String × List (List String × String))) := do
  let db ← database.toOption
  let editions ← supportedEditions.mapM fun e => do
    let ref ← articlePreparedWindows.referenceFor? e
    let selected ← (select db (article.key owner) (.unique e ref)).toOption
    let positions ← selected.locations.toOption
    let expected := CnLaw.Generated.Corpus.Constitution.numberedItemRanges e selected.record.site.position.article
    let first :: rest := expected | none
    guard ((selected.auditNumberedRanges expected).isOk &&
      !(selected.auditNumberedRanges rest).isOk &&
      !(selected.auditNumberedRanges (first :: expected)).isOk &&
      !(selected.auditNumberedRanges ((first.1,first.2.1+1,first.2.2) :: rest)).isOk)
    let root ← positions.source? (.sentence "1" 1 [])
    guard (root.quotation == selected.record.site.source.quotation)
    let list ← (query selected field).toOption
    let children ← list.cursor.children
    guard (children.length == (if e == .amended2018 then oldCount + 1 else oldCount))
    guard ((positions.source? (.sentence "1" 1 [children.length + 1])).isNone)
    let index := selected.record.tree.index
    children.zipIdx.mapM fun (child,i) => do
      let addr := ArticlePosition.sentence "1" 1 [i+1]
      let cursor ← positions.cursor? addr
      let source ← positions.source? addr
      let original ← (list.cursor.numberedItem addr).toOption
      guard (cursor.id == child.id && original.id == child.id)
      guard (source.provision.paragraph == addr.key && source.quotation == child.spelling)
      let spell := fun (node : Occurrence Label Bindings) =>
        ((index.text.drop node.first).take (node.stop - node.first)).toString
      guard (spell child.node == source.quotation &&
        (index.nodes.toList.filter fun node => node.first == child.node.first &&
          node.stop == child.node.stop).length == 1)
      return (source.quotation, [([ref.key],s!"1.{i+1}")])
  return editions.flatten

private def sentenceIndex : PrintedSentenceIndex :=
  ⟨"cn_01_001", [(.ordinary 62, (itemRows article62 `powers `powers.items 15).getD []),
                (.ordinary 63, (itemRows article63 `removals `removals.offices 5).getD [])]⟩

private def items62 (edition : CnLaw.Edition.Reference) : List SourceText :=
  (List.range 16).filterMap fun position =>
    sentenceIndex.findItem? edition (.ordinary 62) 1 (position + 1)

-- 直接查本版项号，并与归档引文反查及正式子树往返核对。
private def itemRoundTrip (article : Nat) (oldCount newCount : Nat) :=
  supportedEditions.all fun named => (editionFamily.reference? named).any fun edition =>
    let length := if named == .amended2018 then newCount else oldCount
    (List.range length).all (fun position =>
      (sentenceIndex.findItem? edition (.ordinary article) 1 (position + 1)).any fun quote =>
        sentenceIndex.find? edition (.ordinary article) quote.quotation == some quote) &&
    (sentenceIndex.findItem? edition (.ordinary article) 1 (length + 1)).isNone &&
    (sentenceIndex.findItem? edition (.ordinary article) 0 1).isNone &&
    (sentenceIndex.findItem? edition (.ordinary article) 1 0).isNone &&
    (sentenceIndex.findItem? edition (.ordinary article) 2 1).isNone

#guard itemRoundTrip 62 15 16
#guard itemRoundTrip 63 5 6

#guard (editionFamily.reference? .amended2018).any fun edition =>
  ((sentenceIndex.findItem? edition (.ordinary 62) 1 7).map (·.quotation)) ==
    some "（七）选举国家监察委员会主任；" &&
  ((sentenceIndex.findItem? edition (.ordinary 63) 1 4).map (·.quotation)) ==
    some "（四）国家监察委员会主任；" &&
  (sentenceIndex.findItem? {edition with instrument := "another law"} (.ordinary 62) 1 7).isNone &&
  (sentenceIndex.findItem? {edition with key := "1900-01-01"} (.ordinary 62) 1 7).isNone &&
  (sentenceIndex.findItem? edition (.ordinary 64) 1 1).isNone

#guard (editionFamily.reference? .amended2004).any fun edition =>
  ((sentenceIndex.findItem? edition (.ordinary 62) 1 7).map (·.quotation)) ==
    some "（七）选举最高人民法院院长；" &&
  ((sentenceIndex.findItem? edition (.ordinary 63) 1 4).map (·.quotation)) ==
    some "（四）最高人民法院院长；"

#guard (editionFamily.reference? .amended2018).any fun edition =>
  let duplicate : PrintedSentenceIndex :=
    ⟨edition.instrument, [(.ordinary 62, [
      ("first text", [([edition.key], "1.7")]),
      ("second text", [([edition.key], "1.7")])
    ])]⟩
  (duplicate.findItem? edition (.ordinary 62) 1 7).isNone

#guard (editionFamily.reference? .amended2018).any fun edition =>
  let separatelyNumbered : PrintedSentenceIndex :=
    ⟨edition.instrument, [(.ordinary 62, [
      ("first paragraph", [([edition.key], "1.7")]),
      ("second paragraph", [([edition.key], "2.7")]),
      ("duplicate edition", [([edition.key, edition.key], "3.7")])
    ])]⟩
  ((separatelyNumbered.findItem? edition (.ordinary 62) 2 7).map (·.quotation)) ==
    some "second paragraph" &&
  (separatelyNumbered.findItem? edition (.ordinary 62) 3 7).isNone


private def itemContent (quote : String) : String :=
  String.join ((quote.splitOn "）").drop 1 |>.intersperse "）")

private def locations62 (n : Nat) := (List.range n).map (fun i => s!"1.{i+1}")

-- Compare the archival item positions to the existing authority bindings.
-- Except for the 2018 insertion, the operative text is retained at a new item number.
#guard supportedEditions.all fun edition =>
  (editionFamily.reference? edition).any fun ref =>
    let current := edition == .amended2018
    let items := items62 ref
    let expected := if current then powers62
      else (powers62.take 6) ++ (powers62.drop 7)
    let intro := "全国人民代表大会行使下列职权："
    items.map (·.provision.paragraph) == locations62 expected.length &&
      (items.map (fun item => itemContent item.quotation)) ==
        (expected.map (fun item => itemContent item.quotation)) &&
      ((pin [article62] (article62.key `powers) edition).any fun site =>
        site.source.quotation == intro ++ String.join (items.map (·.quotation))) &&
      (items.zipIdx.all fun (item, i) =>
        (item.quotation.splitOn "；").length == (if i == 4 || i == 5 then 3 else
          if i + 1 == items.length then 1 else 2))

#guard (editionFamily.reference? .amended2018).any fun ref =>
  let items := items62 ref
  items.map (·.quotation) == powers62.map (·.quotation) &&
    (items.map (·.provision.paragraph)) == powers62.map (·.provision.paragraph) &&
    (sentenceIndex.find? ref (.ordinary 62) "（八）选举国家监察委员会主任；").isNone &&
    (sentenceIndex.find? ref (.ordinary 62) "（四）罢免国家监察委员会主任；").isNone

#guard (editionFamily.reference? .amended2004).any fun ref =>
  (sentenceIndex.find? ref (.ordinary 62) "（七）选举国家监察委员会主任；").isNone &&
  (sentenceIndex.find? ref (.ordinary 62) "（七）选举最高人民法院院长；").any
    (·.provision.paragraph == "1.7")


-- Direct, selected lookup independently checks each item and the 2018 insertion.
private def checkedEdition (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? e | return false
  let .ok s := select db (article62.key `powers) (.unique e ref) | return false
  let .ok locations := s.locations | return false
  let some root := locations.source? (.sentence "1" 1 []) | return false
  let some entry := pin [article62] (article62.key `powers) e | return false
  unless root.quotation == entry.source.quotation && entry.source.provision.paragraph == "1" &&
    article62.sentences.length == 1 && (locations.source? (.sentence "1" 1 [99])).isNone do return false
  let sar := if e == .amended2018 then 14 else 13
  let some special := locations.source? (.sentence "1" 1 [sar]) | return false
  unless special.quotation.contains '区' && special.quotation.endsWith "制度；" do return false
  let .ok h := query s `powers.items | return false
  for i in [1:sar+3] do
    let addr := ArticlePosition.sentence "1" 1 [i]
    let some source := locations.source? addr | return false
    let .ok child := h.cursor.numberedItem addr | return false
    unless source.quotation == child.spelling && source.provision.paragraph == addr.key &&
      source.provision.edition == ref.key && source.provision.article == .ordinary 62 do return false
  let .ok actor := query s `powers.congress | return false
  let .ok target := actor.cursor.resolve `powerOrgans.npcTerm | return false
  -- Independent expected identity from the canonical national congress ID.
  return target.origin.objectReference.toOption == some (.object ⟨"cn-npc"⟩)

#guard supportedEditions.all checkedEdition

-- Two active nodes at the same address make just that edition ambiguous.
private def duplicateAddress : Bool := Id.run do
  let .ok db := database | return false
  let key := article62.key `powers
  let bad := {db with record := fun id e => do
    let record ← db.record id e
    unless e == .enacted1982 && id == key do return record
    let rows := record.tree.rows.map fun row =>
      if row.grammar.address == some (.sentence "1" 1 [14]) then
        {row with grammar := {row.grammar with address := some (.sentence "1" 1 [13])}}
      else row
    let some tree := certify rows | throw .invalidTree
    return {record with tree}}
  for e in supportedEditions do
    let some ref := articlePreparedWindows.referenceFor? e | return false
    let .ok s := select bad key (.unique e ref) | return false
    if e == .enacted1982 then
      let .error .conflict := s.locations | return false
      let .ok list := query s `powers.items | return false
      let .error .conflict := list.cursor.numberedItem (.sentence "1" 1 [13]) | return false
    else
      let .ok idx := s.locations | return false
      unless (idx.source? (.sentence "1" 1 [if e == .amended2018 then 14 else 13])).isSome do return false
  return true

#guard duplicateAddress

-- The archive and National have independent digests. Verify the complete
-- statutory print and all ordered paths before consulting the role bindings.
private def nationalRoles : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? .amended2018 | return false
  let .ok s := select db (article62.key `powers) (.unique .amended2018 ref) | return false
  let .ok list := query s `powers.items | return false
  let law := CnLawNational.S.Constitution.S001.statute
  let digest := CnLawNational.S.Constitution.S001.sha256
  let sec := CnLawNational.S.Constitution.S001.s_62
  let paragraph := SourceText.inEdition ref 62 "1"
    ("全国人民代表大会行使下列职权：" ++ String.join (extracted62.map (·.quote)))
  let outline : NormSemanticsPilot.SourceStructure := ⟨ref,law,law.effectiveDate,digest,digest⟩
  let source : NormSemanticsPilot.CompleteSourceEvidence :=
    ⟨paragraph,sec.subs.map Prod.fst,sec.childPaths⟩
  let check := CnLawNormVerify.checkedNumberedItems? list.cursor
  let some items := check [outline] [source] | return false
  let inside := fun (roots : List (Cursor s)) (name : Lean.Name) (key : String) =>
    match query s name with
    | .ok h => h.cursor.identity == some ⟨key⟩ &&
        roots.any (fun root => root.node.start ≤ h.id && h.id ≤ root.id)
    | _ => false
  let some third := items[2]? | return false
  let some sixth := items[5]? | return false
  let some region := items[13]? | return false
  let .ok enact := third.action `powers.enact | return false
  let .ok amend := third.action `powers.amendBasic | return false
  let .ok choose := sixth.action `powers.chooseMilitary | return false
  let .ok elect := sixth.action `powers.electMilitary | return false
  let .ok decideRegion := region.action `powers.decideRegion | return false
  for item in items do
    for i in [item.item.node.start:item.item.id] do
      let some c := Cursor.at? s i | return false
      for name in c.node.row.names do
        if let .ok action := item.action name then
          if action.action.identity == some ⟨"cn.action.remove"⟩ then return false
          for premise in action.conditions ++ action.qualifications do
            for j in [premise.node.start:premise.id+1] do
              let some p := Cursor.at? s j | return false
              if p.identity == some ⟨"cn.office.vicePresident"⟩ then return false
  return items.length == 16 && decideRegion.action.identity == some ⟨"cn.action.decide"⟩ &&
    enact.action.identity == some ⟨"cn.action.enactBasicLaw"⟩ &&
    amend.action.identity == some ⟨"cn.action.amendBasicLaw"⟩ &&
    inside enact.arguments `powers.otherBasic "cn.lawClass.otherBasicLaw" &&
    inside amend.arguments `powers.otherBasic "cn.lawClass.otherBasicLaw" &&
    choose.action.identity == some ⟨"cn.action.decideNominee"⟩ &&
    inside (choose.conditions ++ choose.qualifications) `powers.nomMilitary "cn.office.militaryChair" &&
    inside choose.arguments `powers.militaryMemberBinding "cn.office.militaryMember" &&
    elect.action.identity == some ⟨"cn.action.elect"⟩ &&
    inside elect.arguments `powers.militaryChairBinding "cn.office.militaryChair" &&
    (check [{outline with expectedDigest := "other"}] [source]).isNone &&
    (check [outline] [{source with full := {paragraph with quotation := paragraph.quotation ++ "另句。"}}]).isNone &&
    (CnLawNormVerify.checkedNumberedItems? third.item [outline] [source]).isNone

#guard nationalRoles
