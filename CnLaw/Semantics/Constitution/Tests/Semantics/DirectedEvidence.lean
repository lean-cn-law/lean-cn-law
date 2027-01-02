-- @audit-support
import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

open CnLaw.Semantics.Constitution.Tests.Sources

namespace CnLaw.Semantics.Constitution.Tests.DirectedEvidence
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Organization CnLaw.Objects

def days := HistoricalCorpus.supportedEditions.zip [19841201,19891201,19941201,20001201,20051201,20201201]

def states := [FactStatus.established,.negated,.undetermined]

def npc : ObjectId := ⟨"cn-npc"⟩
def committee : ObjectId := ⟨"cn-npcsc"⟩
def first : ObjectId := ⟨"case.first"⟩
def other : ObjectId := ⟨"case.other"⟩
def answer : ObjectId := ⟨"cn.constitution.art69.responsibility"⟩
def report : ObjectId := ⟨"cn.constitution.art69.report"⟩

abbrev Claim := CnLaw.Objects.RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText

/-- These are the roles alleged by a witness, independent of the selected
syntax. Negative evidence is a row. Unknown evidence contributes no row. -/
def claim (source : LawSource.SourceText) (day : Nat) (actor : ObjectId)
    (owner : Option ObjectId) (recipient matter action : ObjectId)
    (object : Option ObjectId) (value : FactStatus) : List Claim :=
  let parties : List (ObjectId × ObjectId) := match owner with
    | none => [(⟨"role.actor"⟩,actor)]
    | some institution => [(⟨"role.office"⟩,actor),(⟨"role.institution"⟩,institution)]
  let roles := parties ++ [(⟨"role.recipient"⟩,recipient),(⟨"role.matter"⟩,matter)] ++
    object.toList.map (fun target => (⟨"role.object"⟩,target))
  if value == .undetermined then [] else
    [⟨fun role => roles.lookup role,
      ⟨matter,[],[⟨matter,action,value == .established,⟨fun instant => instant == day⟩,
        .recorded source⟩]⟩⟩]

def data (source : LawSource.SourceText) (day : Nat) (claims : List Claim) :
    CnLaw.Syntax.RelationClaims.EvidenceAt Nat :=
  let reading : LegalModel.ConceptReading :=
    { source, methods := [.literal], conclusion := "行为证据", scopeNote := "仅本次事项" }
  ⟨day,[⟨answer,[reading],[]⟩,⟨report,[reading],[]⟩],claims,fun _ _ => true⟩

def status (answer : Option Bool) : FactStatus :=
  answer.elim .undetermined FactStatus.ofBool

end CnLaw.Semantics.Constitution.Tests.DirectedEvidence
