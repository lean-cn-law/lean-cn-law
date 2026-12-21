import Cost

namespace S1Product
open S1Cost
variable {B P C : Type}
abbrev Cell (B P C : Type) := (B × P) × C

def row (cs : List C) (x : B × P) : List (Cell B P C) := cs.map (fun k => (x,k))
def bundle (cs : List C) (x y z : B × P) := (row cs x ++ row cs y) ++ row cs z
def distinct (x y z : B × P) := x.1 ≠ y.1 ∧ x.1 ≠ z.1 ∧ y.1 ≠ z.1
def catalogue [DecidableEq B] (ps : List (B × P)) (cs : List C) :=
  ps.flatMap (fun x => ps.flatMap (fun y =>
    (ps.filter (fun z => decide (x.1 ≠ y.1 ∧ x.1 ≠ z.1 ∧ y.1 ≠ z.1))).map
      (bundle cs x y)))

theorem listed [DecidableEq B] (ps : List (B × P)) (cs : List C)
    (plan : List (Cell B P C)) :
    plan ∈ catalogue ps cs ↔
      ∃ x ∈ ps, ∃ y ∈ ps, ∃ z ∈ ps, distinct x y z ∧ bundle cs x y z = plan := by
  simp [catalogue,distinct,and_assoc]

def supported (g : Cell B P C → Bool) (add : List (Cell B P C)) (x : B × P) :=
  ∀ c, g (x,c) = true ∨ (x,c) ∈ add

theorem row_exact (cs : List C) (all : ∀ c, c ∈ cs) (g : Cell B P C → Bool)
    (add : List (Cell B P C)) (x : B × P) :
    covers g (row cs x) add ↔ supported g add x := by
  constructor
  · intro h c
    exact h _ (List.mem_map.mpr ⟨c,all c,rfl⟩)
  · intro h a ha
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    exact h c

theorem joined {A : Type} (g : A → Bool) (p q add : List A) :
    covers g (p ++ q) add ↔ covers g p add ∧ covers g q add := by
  constructor
  · intro h
    exact ⟨fun a m => h a (List.mem_append.mpr (.inl m)),
      fun a m => h a (List.mem_append.mpr (.inr m))⟩
  · intro h a m
    exact (List.mem_append.mp m).elim (h.1 a) (h.2 a)

-- ps is the admissible list in a fixed context. It may omit actual products.
def offered (ps : List (B × P)) (g : Cell B P C → Bool) (add : List (Cell B P C))
    (b : B) (p : P) (c : C) :=
  (b,p) ∈ ps ∧ (g ((b,p),c) = true ∨ ((b,p),c) ∈ add)

theorem triple_exact [DecidableEq B] [Nonempty C] (ps : List (B × P)) (cs : List C)
    (all : ∀ c, c ∈ cs) (g : Cell B P C → Bool) (add : List (Cell B P C)) :
    sufficient g (catalogue ps cs) add ↔ JMJoint.three (JMJoint.joint (offered ps g add)) := by
  constructor
  · rintro ⟨plan,mem,ok⟩
    obtain ⟨x,hx,y,hy,z,hz,⟨xy,xz,yz⟩,rfl⟩ := (listed _ _ _).mp mem
    unfold bundle at ok
    rw [joined, joined, row_exact cs all, row_exact cs all, row_exact cs all] at ok
    exact ⟨x.1,y.1,z.1,xy,xz,yz,⟨x.2,fun c => ⟨hx,ok.1.1 c⟩⟩,
      ⟨y.2,fun c => ⟨hy,ok.1.2 c⟩⟩,⟨z.2,fun c => ⟨hz,ok.2 c⟩⟩⟩
  · rintro ⟨a,b,c,ab,ac,bc,⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩
    obtain ⟨k⟩ := (inferInstance : Nonempty C)
    refine ⟨bundle cs (a,u) (b,v) (c,w), (listed _ _ _).mpr
      ⟨_,(hu k).1,_,(hv k).1,_,(hw k).1,⟨ab,ac,bc⟩,rfl⟩, ?_⟩
    unfold bundle
    rw [joined, joined, row_exact cs all, row_exact cs all, row_exact cs all]
    exact ⟨⟨fun i => (hu i).2,fun i => (hv i).2⟩,fun i => (hw i).2⟩

-- All ordered triples are considered. Equivalent permutations can later be
-- quotiented by mutual list inclusion without changing the coverage predicate.
theorem product_minimum [DecidableEq B] [Nonempty C]
    (ps : List (B × P)) (cs : List C) (all : ∀ c, c ∈ cs)
    (g : Cell B P C → Bool) (plan : List (Cell B P C))
    (normal : ∀ q ∈ catalogue ps cs, q.Nodup) (picked : select g (catalogue ps cs) = some plan) :
    JMJoint.three (JMJoint.joint (offered ps g (gap g plan))) ∧
    ∀ x, JMJoint.three (JMJoint.joint (offered ps g x)) → (gap g plan).length ≤ x.length :=
  semantic_minimum g _ plan _ (fun x => (triple_exact ps cs all g x).mp)
    (fun x => (triple_exact ps cs all g x).mpr) normal picked

theorem reduction {A : Type} (g : A → Bool) (ps qs : List (List A))
    (each : ∀ p ∈ ps, ∃ q ∈ qs, q ⊆ p)
    (back : ∀ q ∈ qs, ∃ p ∈ ps, p ⊆ q) (x : List A) :
    sufficient g ps x ↔ sufficient g qs x := by
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨q,hq,sub⟩ := each p hp
    exact ⟨q,hq,fun a ha => h a (sub ha)⟩
  · rintro ⟨q,hq,h⟩
    obtain ⟨p,hp,sub⟩ := back q hq
    exact ⟨p,hp,fun a ha => h a (sub ha)⟩
end S1Product
