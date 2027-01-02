import CnLawNormVerify.ReviewCompetitionSelection
import CnLawNormVerify.Comparison

/-! Optional independent Norm source candidates, not equivalence or application. -/
namespace CnLawNormVerify.ReviewNormSelection
open Lean CnLaw CnLaw.Syntax.Static CnLaw.LawSource NormSemanticsPilot CnLaw.TemporalValidity

structure Provider where
  private mk ::
  snapshot : Snapshot
  effective : String
  fingerprint : String

def provider (snapshot : Snapshot) (statute : Statute) (effective actual expected : String) :
    IO Provider := do
  unless snapshotMatchesSource snapshot statute effective && actual == expected && !actual.isEmpty do
    throw (IO.userError "unbound independent Norm snapshot")
  return ⟨snapshot,effective,actual⟩

private def record (n : Norm) : Json :=
  Json.mkObj [("kind",toJson n.kind),("who",toJson n.who),("what",toJson n.what),
    ("conditions",toJson n.cond),("exceptions",toJson n.exc),("when",toJson n.when),
    ("amount",toJson n.amt),("scope",toJson n.scope),("quote",toJson n.quote),
    ("refs",toJson (n.refs.map fun r => Json.mkObj [("law",toJson r.sec.lawId),
      ("section",toJson r.sec.id),("article",toJson r.sec.articleId.key),
      ("paragraph",toJson r.path),("index",toJson r.idx),("valid",toJson r.valid)]))]

/-- Source-only candidate pairing; no inferred semantic agreement. -/
def augment [DecidableEq E] (provider : Provider) {db : Registry E} {key : ProvisionId}
    (selected : Selected db key) (row : Json) : IO Json := do
  unless selected.ref.instrument == provider.snapshot.law && selected.ref.key == provider.snapshot.edition do
    throw (IO.userError "different independent Norm edition")
  let site := selected.record.site
  let .ok source := row.getObjVal? "source" | throw (IO.userError "missing source")
  let (status,rules) :=
    match db.exactSource (.unique selected.edition selected.ref) site.source with
    | .ok actual =>
      if actual != site then ("ambiguous-source", ([] : List Norm))
      else match lookup site.source.provision provider.snapshot with
      | .found actual =>
        let exact := actual.filter fun (n : Norm) => n.quote == site.source.quotation && n.refs.all Loc.valid
        if exact.isEmpty then ("no-exact-quote",[]) else ("exact-source-candidates",exact)
      | .foundThroughParent .. => ("parent-only-unpaired",[])
      | _ => ("unavailable-source",[])
    | .error _ => ("ambiguous-source",[])
  return row.setObjVal! "normSourceCandidates" (Json.mkObj [
    ("source",source),("status",toJson status),("nationalSourceDigest",toJson provider.fingerprint),
    ("effective",toJson provider.effective),("records",toJson (rules.map record))])

/-- Same selected registry and source traversal, independent review data. -/
def emit [DecidableEq E] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [BoundaryClock Time]
    (archive : Corpus.CorpusData E) (reference : E → Option Edition.Reference)
    (windows : Edition.WindowIndex E Time) (articles : List (Article E Label Bindings))
    (editionKey : String) (provisionKey : Option String) (provider : Provider) : IO Unit :=
  CnLawNormVerify.ReviewEditionSelection.emitUsing archive reference articles editionKey provisionKey
    (fun article selected row => do
      let row ← CnLawNormVerify.ReviewCompetitionSelection.augment windows article selected row
      augment provider selected row)

end CnLawNormVerify.ReviewNormSelection
