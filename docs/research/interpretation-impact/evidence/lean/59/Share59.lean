import Surface59
import Mask59
namespace Share59
open Surface59 Mask59
-- x s y, with a possibly shared prefix and suffix. Both coordinate cores must survive.
structure Frame where
  pre : Txt
  x : Txt
  sign : Txt
  y : Txt
  tailPart : Txt
  deriving DecidableEq, Repr
def divides (t : Txt) := (List.range (t.length+1)).map fun i => (t.take i,t.drop i)
theorem dividesIff (t u v : Txt) : (u,v) ∈ divides t ↔ t = u ++ v := by
  constructor
  · intro m
    obtain ⟨i,_,h⟩ := List.mem_map.mp m
    simp only [Prod.mk.injEq] at h
    rw [← h.1,← h.2,List.take_append_drop]
  · rintro rfl
    exact List.mem_map.mpr ⟨u.length,by simp; omega,by simp⟩

def frames (signs : List Txt) (t : Txt) : List Frame :=
  signs.flatMap fun s => (cuts t s).flatMap fun lr =>
    (divides lr.1).flatMap fun a =>
      ((divides lr.2).map fun b => Frame.mk a.1 a.2 s b.1 b.2).filter
        fun f => !f.x.isEmpty && !f.y.isEmpty
def raw (f : Frame) := (f.pre ++ f.x) ++ (f.sign ++ (f.y ++ f.tailPart))
def Fair (signs : List Txt) (t : Txt) (f : Frame) :=
  f.sign ∈ signs ∧ f.sign ≠ [] ∧ f.x ≠ [] ∧ f.y ≠ [] ∧ t = raw f
theorem frameIff (signs : List Txt) (t : Txt) (f : Frame) :
    f ∈ frames signs t ↔ Fair signs t f := by
  constructor
  · intro h
    obtain ⟨s,ms,h⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨l,r⟩,q,h⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨a,x⟩,m,h⟩ := List.mem_flatMap.mp h
    obtain ⟨q1,c⟩ := List.mem_filter.mp h
    obtain ⟨⟨y,b⟩,n,rfl⟩ := List.mem_map.mp q1
    have e1 := (dividesIff l a x).mp m
    have e2 := (dividesIff r y b).mp n
    obtain ⟨ne,eq⟩ := (splitIff t s l r).mp q
    have nf : x ≠ [] ∧ y ≠ [] := by simpa using c
    exact ⟨ms,ne,nf.1,nf.2,by rw [eq,e1,e2]; rfl⟩
  · rintro ⟨m,n,x,y,rfl⟩
    refine List.mem_flatMap.mpr ⟨f.sign,m,List.mem_flatMap.mpr
      ⟨(f.pre++f.x,f.y++f.tailPart),(splitIff _ _ _ _).mpr ⟨n,rfl⟩,?_⟩⟩
    refine List.mem_flatMap.mpr ⟨(f.pre,f.x),(dividesIff _ _ _).mpr rfl,?_⟩
    exact List.mem_filter.mpr ⟨List.mem_map.mpr
      ⟨(f.y,f.tailPart),(dividesIff _ _ _).mpr rfl,rfl⟩,by simp [x,y]⟩

def select (a gap b : Txt) : Mask :=
  List.replicate a.length true ++ (List.replicate gap.length false ++ List.replicate b.length true)
def left (f : Frame) := select (f.pre ++ f.x) (f.sign ++ f.y) f.tailPart
def right (f : Frame) := select f.pre (f.x ++ f.sign) (f.y ++ f.tailPart)
theorem zeroRun (n : Nat) (m : Mask) :
    blocks (List.replicate n false ++ m) = blocks m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ih
theorem oneRun (n : Nat) (m : Mask) :
    rises (List.replicate n true ++ m) = rises m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ih
def weight (s : Txt) := if s = [] then 0 else 1
theorem solid (v : Txt) : blocks (List.replicate v.length true) = weight v := by
  cases v with
  | nil => rfl
  | cons h t =>
    rw [List.length_cons,List.replicate_succ]
    have z := oneRun t.length []
    simp only [List.append_nil] at z
    simp [blocks,rises,z,firstBit,weight]

theorem price (a gap b : Txt) (hg : gap ≠ []) :
    blocks (select a gap b) = weight a + weight b := by
  cases a with
  | nil =>
    simp [select,zeroRun,solid,weight]
  | cons x xs =>
    cases gap with
    | nil => contradiction
    | cons h r =>
      have z := zeroRun r.length (List.replicate b.length true)
      rw [solid] at z
      unfold select
      rw [List.length_cons,List.replicate_succ,List.cons_append]
      rw [blocks,rises,oneRun,List.length_cons,List.replicate_succ,List.cons_append]
      change blocks _ + 1 = _
      rw [z]
      simp [weight,Nat.add_comm]

theorem sharp {signs : List Txt} {t : Txt} {f : Frame} (ok : f ∈ frames signs t) :
    (left f).length = t.length ∧ (right f).length = t.length ∧
    blocks (left f) = 1 + weight f.tailPart ∧ blocks (right f) = weight f.pre + 1 := by
  obtain ⟨_,ns,hx,hy,e⟩ := (frameIff _ _ _).mp ok
  have a : f.pre ++ f.x ≠ [] := by simp [hx]
  have b : f.y ++ f.tailPart ≠ [] := by simp [hy]
  refine ⟨?_,?_,?_,?_⟩
  · simp [left,select,e,raw,Nat.add_assoc]
  · simp [right,select,e,raw,Nat.add_assoc]
  · rw [left,price _ _ _ (by simp [ns])]
    simp only [weight,a,↓reduceIte]
  · rw [right,price _ _ _ (by simp [ns])]
    simp only [weight,b,↓reduceIte]
end Share59
#print axioms Share59.dividesIff
#print axioms Share59.frameIff
#print axioms Share59.zeroRun
#print axioms Share59.oneRun
#print axioms Share59.solid
#print axioms Share59.price
#print axioms Share59.sharp
