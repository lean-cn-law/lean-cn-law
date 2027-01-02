import Source63
import Dual63
/-!
Generate signed classification conditions with the source structure.
A repeated key denotes the same observation in every occurrence.
A sign is a witnessed, resolved answer to a factual test.
-/
namespace Compile63
open Source63 Margins63

variable {K : Type}
def eval (x : Row K) : Form K → Bool
  | .atom a => x a
  | .both l r => eval x l && eval x r
  | .either l r => eval x l || eval x r
  | .deny l => !eval x l
def inputs : Form K → Bool → List (K × Bool)
  | .atom k,b => [(k,b)]
  | .both l r,b => inputs l b ++ inputs r b
  | .either l r,b => inputs l b ++ inputs r b
  | .deny l,b => inputs l (!b)
def offered (x : Row K) : Row (K × Bool) := fun t => x t.1 == t.2

abbrev DNF (K : Type) := List (List (K × Bool))
def meet (a b : DNF K) := a.flatMap fun p => b.map (p ++ ·)
def clauses : Form K → Bool → DNF K
  | .atom k,b => [[(k,b)]]
  | .both l r,true => meet (clauses l true) (clauses r true)
  | .both l r,false => clauses l false ++ clauses r false
  | .either l r,true => clauses l true ++ clauses r true
  | .either l r,false => meet (clauses l false) (clauses r false)
  | .deny l,b => clauses l (!b)

theorem product (a b : DNF K) (x : Row (K × Bool)) :
    run (meet a b) x = (run a x && run b x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [meet,run,List.any_eq_true,List.mem_flatMap,List.mem_map,Bool.and_eq_true]
  constructor
  · rintro ⟨_,⟨u,i,v,j,rfl⟩,h⟩
    obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp ((List.all_append ..).symm.trans h)
    exact ⟨⟨u,i,l⟩,v,j,r⟩
  · rintro ⟨⟨u,i,l⟩,v,j,r⟩
    exact ⟨_,⟨u,i,v,j,rfl⟩,by simp [l,r]⟩

theorem join (a b : DNF K) (x : Row (K × Bool)) :
    run (a ++ b) x = (run a x || run b x) := by simp [run]

theorem exact_rules (f : Form K) (x : Row K) (b : Bool) :
    run (clauses f b) (offered x) = true ↔ eval x f = b := by
  induction f generalizing b with
  | atom k => simp [clauses,eval,offered,run]
  | deny f ih => cases b <;> simp [eval,clauses,ih]
  | both l r il ir =>
    cases b <;> simp [clauses,eval,product,join,il,ir]
    cases eval x l <;> simp
  | either l r il ir =>
    cases b <;> simp [clauses,eval,product,join,il,ir]

theorem mentions {f : Form K} {b : Bool} {c : List (K × Bool)}
    (m : c ∈ clauses f b) : c ⊆ inputs f b := by
  induction f generalizing c b with
  | atom k =>
    simp [clauses] at m
    subst c
    exact fun _ e => e
  | deny f ih => exact ih m
  | both l r il ir =>
    cases b with
    | false =>
      rcases List.mem_append.mp m with a|a
      · exact fun _ h => List.mem_append_left _ (il a h)
      · exact fun _ h => List.mem_append_right _ (ir a h)
    | true =>
      obtain ⟨u,i,t⟩ := List.mem_flatMap.mp m
      obtain ⟨v,j,rfl⟩ := List.mem_map.mp t
      intro k h
      exact List.mem_append.mpr ((List.mem_append.mp h).imp (fun m => il i m) (fun m => ir j m))
  | either l r il ir =>
    cases b with
    | true =>
      rcases List.mem_append.mp m with a|a
      · exact fun _ h => List.mem_append_left _ (il a h)
      · exact fun _ h => List.mem_append_right _ (ir a h)
    | false =>
      obtain ⟨u,i,t⟩ := List.mem_flatMap.mp m
      obtain ⟨v,j,rfl⟩ := List.mem_map.mp t
      intro k h
      exact List.mem_append.mpr ((List.mem_append.mp h).imp (fun m => il i m) (fun m => ir j m))

theorem enough (f : Form K) (b : Bool) :
    Sep (inputs f b) offered (fun x => eval x f = b) := by
  refine ⟨fun a => run (clauses f b) a = true,?_,fun x => exact_rules f x b⟩
  intro u v l h
  obtain ⟨c,m,hc⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨c,m,List.all_eq_true.mpr
    (fun k a => l k (mentions m a) (List.all_eq_true.mp hc k a))⟩

theorem compile_success {D N : Type} {src : Corpus D} {book : Cards D N K}
    {start : Code D N K} {fuel} {f : Form K}
    (h : resolve src book fuel start = some f) (b : Bool) :
    Reads src book start f ∧ Sep (inputs f b) offered (fun x => eval x f = b) ∧
    ∀ x, run (clauses f b) (offered x) = true ↔ eval x f = b :=
  ⟨sound h,enough f b,fun x => exact_rules f x b⟩

def exportRules (d : DNF K) : Kernel61.Book K Unit :=
  d.map fun c => ((),⟨c,0,fun _ => ()⟩)

theorem rule_book (d : DNF K) (x : Row K) :
    Kernel61.answer (exportRules d) x () = true ↔ run d (offered x) = true := by
  rw [Kernel61.exact_result,run,List.any_eq_true]
  constructor
  · intro h
    cases h with
    | step m ok _ =>
      obtain ⟨c,i,e⟩ := List.mem_map.mp m
      cases e
      exact ⟨c,i,List.all_eq_true.mpr fun l ml => beq_iff_eq.mpr (ok l ml)⟩
  · rintro ⟨c,i,h⟩
    refine .step (r:=⟨c,0,fun _ => ()⟩) ?_ ?_ (fun u => Fin.elim0 u)
    · exact List.mem_map.mpr ⟨c,i,rfl⟩
    · exact fun l m => eq_of_beq (List.all_eq_true.mp h l m)

theorem compiled (f : Form K) (x : Row K) (b : Bool) :
    Kernel61.answer (exportRules (clauses f b)) x () = true ↔ eval x f = b :=
  (rule_book _ x).trans (exact_rules f x b)
end Compile63
