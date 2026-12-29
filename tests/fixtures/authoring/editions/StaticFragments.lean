import CnLaw.Semantics.Constitution.History
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.Continuity

open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution

namespace FragmentTests
formalized_article shifted retained_from .enacted1982
  source 5 retained_from .enacted1982 through .amended2004
  source 6 retained_from .amended2018 where
  | S moved source "1" retained_from .enacted1982 through .amended2004
      source "3" retained_from .amended2018
    | NOUN "甲"
    | VERB "有"
    | NOUN "乙"
    | PUNCT "。"

def test : Option Bool := do
  let key := shifted.key `moved
  let pin := fun (id : ProvisionId) (e : Edition) => do
    guard (id == key)
    let ref ← editionFamily.reference? e
    let (n,i) : ArticleId × Nat := if e == .amended2018 then (6,3) else (5,1)
    return (⟨id,⟨"test","digest",n,[i]⟩,.paragraph (toString i),
      LawSource.SourceText.inEdition ref n (toString i) "甲有乙。"⟩ : Site)
  let corpus := fun id ref => do
    let e ← History.supportedEditions.find? (fun e => editionFamily.reference? e == some ref)
    pin id e
  let db ← (registry editionFamily.reference? corpus pin [shifted]).toOption
  let old ← pin key .enacted1982
  let next ← pin key .amended2018
  let check := db.checkFragments .enacted1982 .amended2018
  let both := check (some [old]) (some [next])
  let root : Fragment := ⟨key,[]⟩
  let part := fun (i : Nat) => (⟨key,[i]⟩ : Fragment)
  let mixed : List (Lineage Fragment) := [
    .merged (part 0) (part 1) (part 0), .split (part 2) (part 1) (part 2),
    .retained (part 3) (part 3)]
  let kept := [Lineage.retained root root]
  let a ← editionFamily.reference? .enacted1982
  let b ← editionFamily.reference? .amended2018
  let left : List (ProvisionId × Edition.Reference × BranchMark) := [
    (key,b,⟨`merge,.merged,[0]⟩),(key,b,⟨`merge,.merged,[1]⟩),
    (key,b,⟨`divide,.split,[2]⟩),(key,b,⟨`period,.retained,[3]⟩)]
  let right : List (ProvisionId × Edition.Reference × BranchMark) := [
    (key,a,⟨`merge,.merged,[0]⟩),(key,a,⟨`divide,.split,[1]⟩),
    (key,a,⟨`divide,.split,[2]⟩),(key,a,⟨`period,.retained,[3]⟩)]
  let pair := db.markedFragments .enacted1982 .amended2018 (some [old]) (some [next]) left
  let earlier ← (db.atEdition key .enacted1982).toOption
  let later ← (db.atEdition key .amended2018).toOption
  let change ← earlier.compareFragment later [0] [0]
  guard (change.sameWording && change.sameShape && !change.contextChanged &&
    change.priorSource.provision.article == 5 && change.nextSource.provision.article == 6)
  guard ((pair right).any (·.length == 3) && (pair right.tail).isNone &&
    (pair (right ++ right)).isNone &&
    (pair (right.map fun (k,_,m) => (k,b,m))).isNone &&
    (pair (right.map fun (k,r,m) => (k,r,{m with change := .merged}))).isNone)
  return both kept && both mixed && !both mixed.tail && !both (kept ++ mixed) &&
    !both [.retained (part 99) root] &&
    !both [.retained (part 0) (part 1),.retained (part 1) (part 0),
      .retained (part 2) (part 2),.retained (part 3) (part 3)] &&
    check (some []) (some [next]) [.inserted root] &&
    check (some [old]) (some []) [.removed root] &&
    !check none (some [next]) [.inserted root] && !check (some [old]) none [.removed root] &&
    !check (some [old]) (some [old]) kept && !check (some [old,old]) (some [next]) kept &&
    !check (some [old]) (some [{next with position := old.position}]) kept
#guard test == some true
end FragmentTests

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
