import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.Continuity

open CnLaw CnLaw.Syntax CnLaw.Syntax.Static

namespace FragmentTests
edition_family for registered "fragment-fixture" titled "Synthetic fragment continuity" where
  enacted ("1982-12-04", 19821204)
  amended ("1988-04-12", 19880412) ("1993-03-29", 19930329) ("1999-03-15", 19990315)
          ("2004-03-14", 20040314) ("2018-03-11", 20180311)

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
    let e ← articleOrdinals.editions.find? (fun e => editionFamily.reference? e == some ref)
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
