import Bindings
namespace S5Project
open S4Front S5 S5Procure S4Tree
structure Item where
  key : String
  leftSide : Bool
  price : Nat
structure Graph where
  id : String
  deps : List (String × List String)
structure Envelope where
  items : List Item
  graphs : List Graph

def domain : List W :=
  [⟨false,false,false⟩,bd,bc,bcd,ab,abd,abc,⟨true,true,true⟩]

-- The observations are constraints on primitive eligibility inputs.
-- They do not contain the upstream decision as a field.
def fact (e : Item) (x : W) :=
  if e.leftSide then x.a || x.c else !(x.a && x.d)

theorem arithmetic (w : W) :
    (w.a || w.c) = true → (!(w.a && w.d)) = true → rule w := by
  rcases w with ⟨a,c,d⟩
  cases a <;> cases c <;> cases d <;> decide

def Graph.roots (g : Graph) := (g.deps.flatMap Prod.snd).eraseDups
def Graph.dep (g : Graph) (root : String) (i : Item) :=
  g.deps.any fun k => k.1 == i.key && k.2.contains root
def Graph.possible (g : Graph) := S5Source.masks g.roots 1
def Graph.assumeOk (g : Graph) (h : List String) (item : Item) :=
  !(S4Loss.off g.dep h item)
def Graph.book (g : Graph) : Book W Item (List String) :=
  ⟨domain,g.possible,g.assumeOk,fact⟩

namespace Envelope
variable (e : Envelope)
def b : Book W Item (Graph × List String) :=
  ⟨domain,e.graphs.flatMap (fun g => g.possible.map (fun h => (g,h))),
    fun v => v.1.assumeOk v.2,fact⟩

theorem sameWorld (s : List Item) (w : W) :
    w ∈ e.b.live s ↔ ∃ g ∈ e.graphs, w ∈ g.book.live s := by
  simp only [Book.live,List.mem_filter,Book.kept,List.any_eq_true]
  constructor
  · rintro ⟨i,u,m,v⟩
    obtain ⟨g,l,h⟩ := List.mem_flatMap.mp m
    obtain ⟨k,j,rfl⟩ := List.mem_map.mp h
    exact ⟨g,l,i,k,j,v⟩
  · rintro ⟨g,m,i,k,l,v⟩
    exact ⟨i,(g,k),List.mem_flatMap.mpr ⟨g,m,List.mem_map.mpr ⟨k,l,rfl⟩⟩,v⟩

theorem minimum {t : List Item} (h : e.b.prepare e.items Item.price bad = some t) :
    (∀ g ∈ e.graphs, ∀ w ∈ g.book.live t,
         shortcut w = S3Port.run S4Four.port (valid w)) ∧
    ∀ z, z ⊆ e.items → (∀ g ∈ e.graphs, ∀ w ∈ g.book.live z, shortcut w = actual w) →
       Pool52.total Item.price t ≤ Pool52.total Item.price z := by
  constructor
  · intro g k x v
    exact support_to_model _ _ _ h x ((sameWorld ..).mpr ⟨g,k,v⟩)
  · intro z i u
    apply (e.b.release _ _ _ _ h).2.1.2.2 z i
    intro w m
    obtain ⟨g,k,v⟩ := (sameWorld ..).mp m
    exact (point w).mpr (u g k w v)

theorem retainCore (a : bc ∈ e.b.live e.items)
    (b : bcd ∈ e.b.live e.items) (c : ab ∈ e.b.live e.items)
    (d : abc ∈ e.b.live e.items) :
    Core (e.b.live e.items) := ⟨a,b,c,d⟩

def policy := e.b.which e.items bad
def plan := e.b.prepare e.items Item.price bad
def price := e.plan.map (Pool52.total Item.price)
def active (w : W) := e.b.live e.items |>.contains w

theorem two (k : Core (e.b.live e.items)) :
    wins read actual (fun _ => 1) menu (e.b.live e.items) 2 ↔ e.policy = .holds := by
  rw [bridge _ _ Item.price k,Book.prepare_iff]
  rfl
end Envelope
end S5Project
