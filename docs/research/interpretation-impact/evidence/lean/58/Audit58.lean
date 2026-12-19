import Optimal58
import Source58
namespace Audit58
open Source58 Tree58 Forest58 Question58 Windows58 Segment58 Cover58 Optimal58
variable {U A W K : Type} {t : List U}

def readings (t : List U) (s : Reading U) := ∃ d, Seg d 0 t s

theorem inRule {N F : Type} {g : Grammar N F} {s : N} {u : F → Prop} {a : F}
    (p : Profile g s u) (h : u a) : ∃ r ∈ g, a ∈ r.marks := by
  induction p with
  | make r m _ _ ih =>
    rcases h with ha|⟨j,hj⟩
    · exact ⟨r,m,ha⟩
    · exact ih j hj

theorem universal {a : Window U} :
    (∃ s, readings t s ∧ s a) ↔ a ∈ windows t := by
  classical
  constructor
  · rintro ⟨s,⟨d,h⟩,m⟩
    obtain ⟨r,mr,mf⟩ := inRule (fullIff.mpr h) m
    rcases List.mem_cons.mp mr with e|e
    · subst r
      simp [finish] at mf
    · obtain ⟨⟨i,w⟩,ms,rfl⟩ := List.mem_map.mp e
      have eq : a = (i,w) := List.mem_singleton.mp mf
      rw [eq]
      exact (subscan.mp ms).2
  · intro m
    obtain ⟨s,ms,h⟩ := covers t a m
    exact ⟨s,⟨_,genuine t s ms⟩,h⟩

theorem actualCapacity [DecidableEq U] {a : Window U} :
    a ∈ may (lex t (alphabet t)) 0 ↔ a ∈ windows t := by
  constructor
  · intro h
    obtain ⟨s,p,m⟩ := (extraction t (alphabet t) a).mp h
    exact universal.mp ⟨s,⟨_,p⟩,m⟩
  · exact allUnknown

-- Testing a reading here means checking all the atomic observations on all
-- feasible pairs, not executing a single yes/no query on one case.
def Screen (t : List U) (ss : List (Reading U)) :=
  ∀ field : Bool → Window U → Cell Unit,
    Safe (fun s => s ∈ ss) field (fun _ => ()) → Safe (readings t) field (fun _ => ())

theorem replaceAll {ss : List (Reading U)} (c : Covers t ss) (field : W → Window U → Cell A)
    (key : W → K) (checked : Safe (fun s => s ∈ ss) field key) :
    Safe (readings t) field key := by
  apply (sufficientIff (readings t) field key).mp
  intro a m
  exact (sufficientIff (fun s => s ∈ ss) field key).mpr checked a (c a (universal.mp m))

theorem screenIff (t : List U) (ss : List (Reading U)) :
    Screen t ss ↔ Covers t ss := by
  classical
  constructor
  · intro h a m
    apply Classical.byContradiction
    intro miss
    let field := fun (x : Bool) b => Cell.known (A:=Unit) (if b = a then x else false)
    have st : Safe (fun s => s ∈ ss) field (fun _ => ()) := by
      apply (sufficientIff (fun s => s ∈ ss) field _).mp
      rintro b ⟨s,ms,hb⟩ x y _
      have ne : b ≠ a := fun e => miss ⟨s,ms,e ▸ hb⟩
      simp [field,ne]
    have bad := (sufficientIff (readings t) field _).mpr (h field st) a
      (universal.mpr m) false true rfl
    simp [field] at bad
  · exact fun c field => replaceAll c field (fun _ => ())

theorem bestScreen (t : List U) :
    Genuine t (alphabet t) (catalog t) ∧ Screen t (catalog t) ∧
    (catalog t).length = ((t.length+1)*(t.length+1))/4 ∧
    ∀ d ss, Genuine t d ss → Screen t ss → (catalog t).length ≤ ss.length := by
  obtain ⟨g,c,e,b⟩ := optimum t
  exact ⟨g,(screenIff _ _).mpr c,e,fun d ss v s => b d ss v ((screenIff _ _).mp s)⟩

-- Complete source spelling and finite explicit references, with no silent
-- deletion of a possible atom. Different paragraphs retain their own sites.
theorem reachable {V : Type} [DecidableEq V] {I : Type} {d : List (Part V U I)} {s x : V}
    {i : Nat} {w : List U} :
    (x,Trace58.Need.atom (i,w)) ∈ inventory d s ↔
      Trace58.Path (refer d) s x ∧ ∃ p ∈ d, p.id = x ∧
        ∃ v, readings p.body v ∧ v (i,w) := by
  rw [inventoryIff]
  simp only [At,universal,allWindows]
  constructor
  · rintro ⟨h,n,p,mp,e,m⟩
    exact ⟨h,p,mp,e,n,m⟩
  · rintro ⟨h,p,mp,e,n,m⟩
    exact ⟨h,n,p,mp,e,m⟩
end Audit58
#print axioms Audit58.inRule
#print axioms Audit58.universal
#print axioms Audit58.actualCapacity
#print axioms Audit58.replaceAll
#print axioms Audit58.screenIff
#print axioms Audit58.bestScreen
#print axioms Audit58.reachable
