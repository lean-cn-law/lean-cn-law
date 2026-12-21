import History
import GZ12

/- Multiple claims about the same feasible row. This is reconstruction
   of a vector. It does NOT equate marginals with a joint relation. -/
namespace S4Joint
open S4Menu S4Tree S4Permit Adaptive Pool52
variable {W Q R A B : Type} (read : W → Q → R) (a : W → A) (b : W → B)
    (price : Q → Nat) (menu : List Q) (xs : List W)
def target (w : W) := (a w,b w)

theorem iffBoth (focus : W → Bool) (qs : List Q) :
    works read (target a b) xs focus qs ↔
      works read a xs focus qs ∧ works read b xs focus qs := by
  constructor
  · intro h
    exact ⟨fun x m f z n e => congrArg Prod.fst (h x m f z n e),
      fun x m f z n e => congrArg Prod.snd (h x m f z n e)⟩
  · rintro ⟨h,k⟩ x m f z n e
    exact Prod.ext (h x m f z n e) (k x m f z n e)

theorem plus (u v : List Q) : total price (u ++ v) = total price u + total price v := by
  induction u with
  | nil => simp [total]
  | cons _ _ ih => simp [total,ih,Nat.add_assoc]

theorem fixedRange (focus : W → Bool) (p l r : List Q)
    (both : costed read (target a b) price menu xs focus p)
    (left : costed read a price menu xs focus l)
    (right : costed read b price menu xs focus r) :
    max (total price l) (total price r) ≤ total price p ∧
    total price p ≤ total price l + total price r := by
  obtain ⟨m,n⟩ := (iffBoth ..).mp both.2.1
  constructor
  · have l1 := left.2.2 _ both.1 m
    have l2 := right.2.2 _ both.1 n
    omega
  · rw [← plus]
    refine both.2.2 (l++r) ?_ ((iffBoth ..).mpr ⟨?_,?_⟩)
    · intro q e
      exact (List.mem_append.mp e).elim (fun i => left.1 i) (fun i => right.1 i)
    · exact extendDocs _ _ xs (fun _ i => List.mem_append.mpr (.inl i)) _ left.2.1
    · exact extendDocs _ _ xs (fun _ i => List.mem_append.mpr (.inr i)) _ right.2.1

def together (v : Tree Q R B) : Tree Q R A → Tree Q R (A × B)
  | .stop x => convert (fun _ r => r) (fun y => (x,y)) v
  | .ask q k => .ask q (fun r => together v (k r))

theorem tandem (v : Tree Q R B) (t : Tree Q R A)
    (right : allowed menu v) (left : allowed menu t) :
    allowed menu (together v t) ∧ ∀ w ∈ xs,
      path read w (together v t) = path read w t ++ path read w v ∧
      run read w (together v t) = (run read w t,run read w v) := by
  induction t with
  | stop x =>
    exact convertOk read read xs menu (fun _ r => r) (fun y => (x,y)) (fun _ _ _ _ => rfl) v right
  | ask q k ih =>
    refine ⟨⟨left.1,fun v => (ih _ (left.2 v)).1⟩,?_⟩
    intro w m
    obtain ⟨p,h⟩ := (ih _ (left.2 (read w q))).2 w m
    simp [together,path,run,p,h]

theorem next (l r : Nat) (left : wins read a price menu xs l)
    (right : wins read b price menu xs r) :
    wins read (target a b) price menu xs (l+r) := by
  obtain ⟨t,u⟩ := left
  obtain ⟨v,z⟩ := right
  obtain ⟨ok,h⟩ := tandem read menu xs v t z.1 u.1
  refine ⟨_,ok,?_⟩
  intro w m
  obtain ⟨p,e⟩ := h w m
  rw [p,e,plus,(u.2 w m).1,(z.2 w m).1]
  exact ⟨rfl,Nat.add_le_add (u.2 w m).2 (z.2 w m).2⟩

theorem either (live : ∃ w, w ∈ xs) (n : Nat)
    (both : wins read (target a b) price menu xs n) :
    wins read a price menu xs n ∧ wins read b price menu xs n :=
  ⟨transfer read read _ _ xs _ _ live (fun _ _ _ _ _ _ h => h)
     (fun _ _ _ _ h => congrArg Prod.fst h) n both,
   transfer read read _ _ xs _ _ live (fun _ _ _ _ _ _ h => h)
     (fun _ _ _ _ h => congrArg Prod.snd h) n both⟩

-- Buying individual minimum files may be strictly suboptimal even when
-- these optima are unique. Neither individual purchase is redundant by itself.
def ask (w : Bool × Bool) (q : Nat) : Bool × Bool :=
  if q = 0 then (w.1,false) else if q = 1 then (false,w.2) else w
def cost (q : Nat) := if q < 2 then 2 else 3
def pick {T : Type} [DecidableEq T] (f : Bool × Bool → T) :=
  select ask f cost [0,1,2] S4GZ.rows (fun _ => true)
theorem failMerge :
    pick Prod.fst = some [0] ∧ pick Prod.snd = some [1] ∧
    pick id = some [2] ∧ total cost [2] < total cost [0,1] := by decide

end S4Joint
