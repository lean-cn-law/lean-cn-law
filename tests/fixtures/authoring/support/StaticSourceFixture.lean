import CnLaw.Kernel.Syntax.Tree.Nominal

namespace AuthoringFixtureSupport
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects

variable {E : Type} [DecidableEq E]

def oid (name : String) : ObjectId := ⟨"fixture." ++ name⟩

/-- Test pins are independent quotations: never synthesize the source text
from the tree being checked. -/
def archive (articles : List (Article E Label Bindings))
    (ref : E → Option CnLaw.Edition.Reference) (editions : List E)
    (printed : ProvisionId → E → Option (ArticleId × String × String)) : Option (Registry E) := do
  let pin := fun (id : ProvisionId) (e : E) => do
    let edition ← ref e
    let (number,paragraph,text) ← printed id e
    return (⟨id,⟨"fixture","fixture-digest",number,[← paragraph.toNat?]⟩,.paragraph paragraph,
      LawSource.SourceText.inEdition edition number paragraph text⟩ : Site)
  (registry ref (fun id r => do
    let e ← editions.find? (fun e => ref e == some r)
    pin id e) pin articles).toOption

def field {db : Registry E} {key : ProvisionId} (s : Selected db key)
    (name : Lean.Name) : Option (Cursor s) := (query s name).toOption.map (·.cursor)

def identities {db : Registry E} {key : ProvisionId} {s : Selected db key}
    (cs : List (Cursor s)) : Option (List ObjectId) :=
  cs.mapM fun c => do (← c.nominalHead.toOption).objectId.toOption

def selectedEdit {db : Registry E} {key : ProvisionId} (s : Selected db key)
    (edit : Nat → Row Label Bindings → Row Label Bindings) : Option (Registry E) := do
  let rows := s.record.tree.rows.zipIdx.map fun (row,i) => edit i row
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text)
  let replace (k : ProvisionId) (atEdition : E) : Except Failure (Record Label Bindings) :=
    if k == key && atEdition == s.edition then .ok ⟨s.record.site,tree⟩
    else db.record k atEdition
  return {db with record := replace}

def atPath {db : Registry E} {key : ProvisionId} (s : Selected db key)
    (path : List Nat) : Option (Cursor s) := do
  let root ← Cursor.at? s (s.record.tree.index.nodes.size - 1)
  path.foldlM (fun node i => do (← node.children)[i]?) root

def singleArchive {E : Type} [DecidableEq E] (articles : List (Article E Label Bindings))
    (ref : E → Option CnLaw.Edition.Reference) (editions : List E)
    (key : ProvisionId) (text : String) : Option (Registry E) := do
  let pin := fun (id : ProvisionId) (e : E) => do
    guard (id == key)
    let edition ← ref e
    return (⟨id,⟨"fixture","fixture-digest",1,[1]⟩,.paragraph "1",
      LawSource.SourceText.inEdition edition 1 "1" text⟩ : Site)
  (registry ref (fun id r => do
    let e ← editions.find? (fun e => ref e == some r)
    pin id e) pin articles).toOption

def edited {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId}
    (s : Selected db key) (edit : Row Label Bindings → Row Label Bindings) : Option (Registry E) := do
  let tree ← certify (s.record.tree.rows.map edit)
  guard (tree.index.text == s.record.tree.index.text)
  let replace (k : ProvisionId) (atEdition : E) : Except Failure (Record Label Bindings) :=
    if k == key && atEdition == s.edition then .ok ⟨s.record.site,tree⟩
    else db.record k atEdition
  return {db with record := replace}

/-- A shared independent printing table must contain each actual local
source owner exactly once, with no stale entries or ambiguous local names. -/
def printedOwnersMatch {G V : Type} (articles : List (Article E G V))
    (printedOwners : List Lean.Name) : Bool :=
  let owners := articles.flatMap Article.owners
  owners.eraseDups.length == owners.length &&
    printedOwners.eraseDups.length == printedOwners.length &&
    owners.length == printedOwners.length &&
    owners.all (fun owner => printedOwners.contains owner)

end AuthoringFixtureSupport
