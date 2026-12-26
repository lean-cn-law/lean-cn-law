import Profile62
import Scan62
/-!
Transparent finite checker. Π is a supplied list of pools, never discovered
from text by this program. If Π is empty there is no authority to release.
Positive/negative facts and the answer alphabet must be externally licensed.
-/
namespace Machine62
open Scan62 Core62 Durable62 Converge62 Isolation62 Weak62 PeerC62
variable {W G K I : Type}
def Family (ps : List (List W)) (X : W → Prop) := ∃ xs ∈ ps, X = InList xs
def follow (tests : List K) (e : K → W → Bool) (w v : W) :=
  tests.all (fun k => !e k w || e k v)

def update (ps : List (List W)) (tests : List K) (e : K → W → Bool)
    (gs : List G) (q : G → W → Bool) (o : G → Bool) (p : W → W → Bool) (w : W) :=
  ps.all fun xs => xs.all fun v =>
    !(follow tests e w v) ||
      ((gs.all fun g => !q g v || o g) &&
       (gs.all fun g => !o g || xs.any (fun t => p v t && q g t)))

variable (ps : List (List W)) (tests : List K) (e : K → W → Bool)
    (gs : List G) (q : G → W → Bool) (o : G → Bool)
def iter : Nat → W → Bool
| 0 => fun _ => true
| n+1 => update ps tests e gs q o (fun _ => iter n)
def robust := update ps tests e gs q o (follow tests e)
def anyLive (r : W → Bool) := ps.any (fun xs => xs.any r)
def eachLive (r : W → Bool) := !ps.isEmpty && ps.all (fun xs => xs.any r)

theorem follows (fullK : ∀ k, k ∈ tests) (w v : W) :
    follow tests e w v = true ↔ Follows (allowed e) w v := by
  simp only [follow,List.all_eq_true,disj,fullK,true_implies,Follows,allowed]

theorem check (fullK : ∀ k, k ∈ tests) (fullG : ∀ g, g ∈ gs) (p : W → W → Bool) (w : W) :
    update ps tests e gs q o p w = true ↔ ∀ v, Follows (allowed e) w v →
      ∀ X, Family ps X → X v →
        Safe (rel q) (says o) v ∧
        ∀ g, says o g → Hit X (fun t => p v t = true ∧ rel q g t) := by
  simp only [update,List.all_eq_true,disj,follows tests e fullK,
    Bool.and_eq_true,fullG,true_implies,List.any_eq_true,Safe,rel,says,Hit]
  constructor
  · rintro a v b X ⟨xs,m,rfl⟩ h
    exact a xs m v h b
  · exact fun a xs m v h b => a v b _ ⟨xs,m,rfl⟩ h

theorem stages (fullK : ∀ k, k ∈ tests) (fullG : ∀ g, g ∈ gs) (n : Nat) (w : W) :
    iter ps tests e gs q o n w = true ↔
      Stage (Family ps) (allowed e) (rel q) (says o) n w := by
  induction n generalizing w with
  | zero => simp [iter,Stage]
  | succ n ih =>
    rw [iter,check ps tests e gs q o fullK fullG]
    simp only [Stage,Step,ih]

theorem compute (fullK : ∀ k, k ∈ tests) (fullG : ∀ g, g ∈ gs)
    (ws : List W) (cov : Cover (allowed e) ws) (w : W) :
    iter ps tests e gs q o ws.length w = true ↔
      Core (Family ps) (allowed e) (rel q) (says o) w := by
  rw [stages ps tests e gs q o fullK fullG,terminates cov]

theorem durable (fullK : ∀ k, k ∈ tests) (fullG : ∀ g, g ∈ gs) (w : W) :
    robust ps tests e gs q o w = true ↔
      Guard (Family ps) (allowed e) (rel q) (says o) w := by
  rw [robust,check ps tests e gs q o fullK fullG]
  simp only [follows tests e fullK]
  constructor
  · intro a v b X x z g
    refine ⟨(a v b X x z).2 g,?_⟩
    rintro ⟨u,i,t,k⟩
    exact (a u (fun j s => t j (b j s)) X x i).1 g k
  · intro a v b X x z
    have t := a v b X x z
    exact ⟨fun g k => (t g).mpr ⟨v,z,fun _ j => j,k⟩,fun g => (t g).mp⟩

theorem any_live (r : W → Bool) :
    anyLive ps r = true ↔ Live (Family ps) (says r) := by
  simp only [anyLive,List.any_eq_true,Live,Family,Hit,says]
  constructor
  · rintro ⟨xs,m,w,n,h⟩
    exact ⟨_,⟨xs,m,rfl⟩,w,n,h⟩
  · rintro ⟨_,⟨xs,m,rfl⟩,w,n,h⟩
    exact ⟨xs,m,w,n,h⟩

theorem all_live (r : W → Bool) :
    eachLive ps r = true ↔ (∃ X, Family ps X) ∧ AllLive (Family ps) (says r) := by
  have one : (!ps.isEmpty) = true ↔ ∃ X, Family ps X := by
    cases ps with
    | nil => simp [Family]
    | cons h t =>
      exact ⟨fun _ => ⟨_,h,by simp,rfl⟩,fun _ => rfl⟩
  simp only [eachLive,Bool.and_eq_true,one,List.all_eq_true,List.any_eq_true]
  apply and_congr_right
  intro _
  constructor
  · rintro h _ ⟨xs,m,rfl⟩
    exact h xs m
  · exact fun h xs m => h _ ⟨xs,m,rfl⟩

theorem valid [DecidableEq W] (l u : List W) (idx : List I) (f : I → W → Bool) (fullI : ∀ i, i ∈ idx) :
    ((l.all fun w => decide (w ∈ u)) && (idx.all fun i => u.any (f i))) = true ↔
       Fits (InList l) (InList u) (rel f) (InList u) := by
  simp [List.all_eq_true,List.any_eq_true,Fits,InList,rel,Hit,fullI]

end Machine62
