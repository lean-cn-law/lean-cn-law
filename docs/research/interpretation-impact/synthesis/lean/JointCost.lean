import Parentage
import Block
/- Price the premise checks too. Each accepted item is one content,
   same-origin, or separation check; scope, losses and prices are fixed.
   No check asks for the final outcome. -/
namespace S6.Bill
open File Pool52
inductive Item (I E : Type) where
  | content (e : E)
  | link (i j : I)
  | split (i j : I)
deriving DecidableEq

variable {I W E : Type} (k : Nat) (dep : E → I → Prop)
  (d : W → Prop) (a : E → W → Prop) (bad : W → Prop)
  (menu s : List (Item I E))

def log (q : List (Item I E)) : File I :=
  ⟨fun i j => Item.link i j ∈ q,fun i j => Item.split i j ∈ q⟩
def contents (q : List (Item I E)) (e : E) := Item.content e ∈ q
def live (q : List (Item I E)) (w : W) := (log q).Possible k dep d a (contents q) w
def permits (q : List (Item I E)) := ∃ w, live k dep d a q w
def works (q : List (Item I E)) := ∀ w, live k dep d a q w → ¬ bad w

theorem okDown (ok : (log menu).OK) (sub : s ⊆ menu) : (log s).OK := by
  obtain ⟨r,v⟩ := (log menu).feasible.mpr ok
  exact (log s).feasible.mp ⟨r,v.1,fun i j h => v.2.1 i j (sub h),
    fun i j h => v.2.2 i j (sub h)⟩

theorem retained (sub : s ⊆ menu) (w : W) (p : live k dep d a menu w) :
    live k dep d a s w := by
  obtain ⟨⟨r,f⟩,wd,⟨v,m⟩,a1⟩ :=
    ((log menu).obstruction k dep d a (contents menu) w).mpr p
  apply ((log s).obstruction k dep d a (contents s) w).mp
  have v1 : (log s).Valid r := ⟨v.1, fun i j t => v.2.1 i j (sub t),
    fun i j t => v.2.2 i j (sub t)⟩
  exact ⟨(r,f),wd,⟨v1,m⟩,fun e h => a1 e (sub h)⟩

-- Removing a name link can create new class masks. Test both
-- directions of the mark equivalence, including unmarked endpoints.
abbrev Attack (I W : Type) (n : Nat) := W × (I → Fin n → Prop)
def foe (z : Attack I W k) := d z.1 ∧ bad z.1 ∧ Simple z.2
def passes (z : Attack I W k) : Item I E → Prop
  | .content e => ¬a e z.1 → Hit dep z.2 e
  | .link i j => ∀ c, z.2 i c ↔ z.2 j c
  | .split i j => ∀ c, z.2 i c → ¬ z.2 j c

theorem misses (ok : (log s).OK) (w : W) :
    live k dep d a s w ∧ bad w ↔
      ∃ f, foe (I := I) k d bad (w,f) ∧ ∀ x ∈ s, passes k dep a (w,f) x := by
  constructor
  · rintro ⟨⟨wd,_,f,⟨const,simple,diff⟩,cover⟩,bw⟩
    refine ⟨f,⟨wd,bw,simple⟩,?_⟩
    intro x h
    cases x with
    | content e => exact cover e h
    | link i j => exact fun c => ⟨const i j c (.edge h),const j i c (.back (.edge h))⟩
    | split i j => exact fun c => diff i j c h
  · rintro ⟨f,⟨wd,bw,simple⟩,escaped⟩
    have same : ∀ i j, (log s).Path i j → ∀ c, f i c ↔ f j c := by
      intro i j p
      induction p with
      | here _ => exact fun _ => Iff.rfl
      | edge h => exact escaped (.link _ _) h
      | back _ ih => exact fun c => (ih c).symm
      | next _ _ ih ih' => exact fun c => (ih c).trans (ih' c)
    exact ⟨⟨wd,ok,f,⟨fun i j c p => (same i j p c).mp,simple,
      fun i j c t => escaped (.split i j) t c⟩,
      fun e h => escaped (.content e) h⟩,bw⟩

-- Finite representatives are enough even for infinite identifier
-- types. Only behaviour on the admitted catalogue must be preserved.
variable {Z : Type} (zs : List Z) (decode : Z → Attack I W k)
  (hit : Z → Item I E → Bool) (price : Item I E → Nat)
def Table :=
  (∀ z ∈ zs, foe k d bad (decode z)) ∧
  (∀ u, foe k d bad u → ∃ z ∈ zs, ∀ x ∈ menu, passes k dep a u x → passes k dep a (decode z) x) ∧
  ∀ z ∈ zs, ∀ x ∈ menu, hit z x = false ↔ passes k dep a (decode z) x

theorem blocks (t : Table k dep d a bad menu zs decode hit) (ok : (log menu).OK)
    (sub : s ⊆ menu) :
    S5Block.hits zs hit s ↔ works k dep d a bad s := by
  constructor
  · intro h w l y
    obtain ⟨f,z,u⟩ := (misses k dep d a bad s (okDown menu s ok sub) w).mp ⟨l,y⟩
    obtain ⟨j,m,c⟩ := t.2.1 (w,f) z
    obtain ⟨x,o,v⟩ := h j m
    exact Bool.noConfusion (v.symm.trans ((t.2.2 _ m x (sub o)).mpr (c x (sub o) (u x o))))
  · intro h z m
    apply Classical.byContradiction
    intro no
    have p : ∀ x ∈ s, passes k dep a (decode z) x := by
      intro x i
      apply (t.2.2 z m x (sub i)).mp
      cases u : hit z x with
      | false => rfl
      | true => exact (no ⟨x,i,u⟩).elim
    have badLive := (misses k dep d a bad s (okDown menu s ok sub) (decode z).1).mpr
      ⟨(decode z).2,t.1 z m,p⟩
    exact h _ badLive.1 badLive.2

-- The optimum is relative to the admitted menu. Its own positive
-- witness survives. Every cheaper admissible selection has a live foe.
theorem optimum (t : Table k dep d a bad menu zs decode hit) (life : permits k dep d a menu)
    (out : S5Block.solve zs hit price menu = some s) :
    s ⊆ menu ∧ permits k dep d a s ∧ works k dep d a bad s ∧
    ∀ q : List (Item I E), q ⊆ menu → total price q < total price s →
      ∃ w, live k dep d a q w ∧ bad w := by
  obtain ⟨w,p⟩ := life
  have v := S5Block.best zs hit price menu s out
  have ok : (log menu).OK := p.2.1
  refine ⟨v.1,⟨w,retained k dep d a menu s v.1 w p⟩,
    (blocks k dep d a bad menu s zs decode hit t ok v.1).mp v.2.1,?_⟩
  intro q sub cheaper
  obtain ⟨z,m,vz⟩ := S5Block.cheaper zs hit price menu s v q sub cheaper
  exact ⟨(decode z).1,(misses k dep d a bad q (okDown menu q ok sub) (decode z).1).mpr
    ⟨(decode z).2,t.1 z m,fun x h => (t.2.2 _ m x (sub h)).mp (vz x h)⟩⟩

theorem refusal (t : Table k dep d a bad menu zs decode hit) (ok : (log menu).OK) :
    S5Block.solve zs hit price menu = none ↔ ¬works k dep d a bad menu := by
  rw [S5Block.no,blocks k dep d a bad menu menu zs decode hit t ok (fun _ x => x)]
end S6.Bill
