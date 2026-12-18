namespace Tables27
open Reach27 Generate27 Feed27
def layers (d : Nat) := expand edges [16] d
def coupled : List Bool → Bool
  | [_,a,_,b,_,c] => (a == b) && (b == c)
  | _ => false
def wide := gen panel (fun _ => true)
def narrow := gen panel coupled
def zig := [true,false,true,true,true,false]
theorem reaches (i : Nat) :
    Seen (· ∈ [16]) (fun x y => y ∈ edges x) i ↔ i ∈ layers 2 := by
  refine (stable edges [16] 2 ?_ i).symm
  intro a h
  simp [expand,edges] at h ⊢
  omega
theorem depthOneLoss : 1200 ∉ layers 1 ∧ 1200 ∈ layers 2 := by decide
theorem different : zig ∈ wide ∧ zig ∉ narrow := by decide
theorem counts : wide.length = 8 ∧ narrow.length = 2 := by decide
theorem eachCell (i : Nat) (h : i < zig.length) :
    ∃ t ∈ narrow, t[i]? = zig[i]? := by
  have b : i < 6 := h
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact ⟨[true,false,true,false,true,false],by decide,by decide⟩
                  | exact ⟨[true,true,true,true,true,true],by decide,by decide⟩

def mask : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2 * mask bs
#eval "wide:" ++ reprStr (wide.map mask)
#eval "narrow:" ++ reprStr (narrow.map mask)
#eval "nodes:" ++ reprStr ((layers 2).eraseDups)
end Tables27

#print axioms Tables27.reaches
#print axioms Tables27.depthOneLoss
#print axioms Tables27.different
#print axioms Tables27.counts
#print axioms Tables27.eachCell
