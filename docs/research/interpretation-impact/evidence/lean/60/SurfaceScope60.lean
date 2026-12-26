import Ellipsis60
import Grouping60
namespace SurfaceScope60
open Surface59 Ellipsis60 Grouping60
-- Avoid flattening windows. Position, segmented terms and the response travel together.
def possible (ok : Txt → Bool) (start sep stop input : Txt) (v : Txt → Bool) :=
  (generate ok start sep stop input).flatMap fun p =>
    [(p,view (broad p.2) v),(p,view (each p.2) v)]
abbrev Permit := Window → List Txt → Group Txt → Prop
def Bounded (allow : Permit) :=
  ∀ (w : Window) (xs : List Txt), xs ≠ [] →
    (∀ g, allow w xs g → covers xs g) ∧ allow w xs (broad xs) ∧ allow w xs (each xs)
theorem exact (ok : Txt → Bool) (start sep stop input l t r : Txt) (xs : List Txt)
    (v : Txt → Bool) (out : Bool) (allow : Permit) (okA : Bounded allow) :
    (((l,t,r),xs),out) ∈ possible ok start sep stop input v ↔
      (start ≠ [] ∧ stop ≠ [] ∧ input = l ++ (start ++ (t ++ (stop ++ r))) ∧ Seg ok sep t xs) ∧
      ∃ g, allow (l,t,r) xs g ∧ view g v = out := by
  constructor
  · intro m
    obtain ⟨p,h,u⟩ := List.mem_flatMap.mp m
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at u
    rcases u with ⟨eq,a⟩|⟨eq,b⟩
    · subst p
      have loc := (occurrence _ _ _ _ _).mp h
      exact ⟨loc,_,(okA _ _ (size loc.2.2.2).1).2.1,a.symm⟩
    · subst p
      have loc := (occurrence _ _ _ _ _).mp h
      exact ⟨loc,_,(okA _ _ (size loc.2.2.2).1).2.2,b.symm⟩
  · rintro ⟨loc,found⟩
    have ne := (size loc.2.2.2).1
    obtain ⟨cov,a,b⟩ := okA (l,t,r) xs ne
    refine List.mem_flatMap.mpr ⟨((l,t,r),xs),(occurrence _ _ _ _ _).mpr loc,?_⟩
    rcases (hull ne _ cov a b v out).mp found with eq|eq
    · exact List.mem_cons.mpr (.inl (by rw [← eq]))
    · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (by rw [← eq])))
def family (_ : Window) (xs : List Txt) (g : Group Txt) := covers xs g
theorem inside : Bounded family :=
  fun _ _ h => ⟨fun _ m => m,boundaries h⟩
def free (sep : Txt) (w : Txt) := !Front60.part sep w
def atomA := "注意".toList
def atomB := "理解".toList
def joiner := "或者".toList
def speech := "没有".toList
def topic := "与其有重大利害关系的条款".toList
def body := atomA ++ (joiner ++ atomB)
theorem actual (l r : Txt) :
    ((l,body,r),[atomA,atomB]) ∈ generate (free joiner) speech joiner topic
      (l ++ (speech ++ (body ++ (topic ++ r)))) :=
  (occurrence _ _ _ _ _).mpr ⟨by decide,by decide,rfl,.more (by decide) (by decide) (by decide)
    (.one (by decide) (by decide))⟩
-- Strengthen the empty/unknown distinction by making failure of a root question explicit.
theorem absent (ok : Txt → Bool) (a b c s : Txt) (v : Txt → Bool)
    (h : Front60.part a s = false) : possible ok a b c s v = [] := by
  have z : cuts s a = [] := by
    cases e : cuts s a with
    | nil => rfl
    | cons hd tl =>
      rcases hd with ⟨p,q⟩
      obtain ⟨n,t⟩ := (splitIff s a p q).mp (by rw [e]; exact List.mem_cons_self)
      have yes := (Front60.partIff a s).mpr ⟨n,p,q,t⟩
      simp [yes] at h
  simp [possible,generate,windows,z]
end SurfaceScope60

#print axioms SurfaceScope60.exact
#print axioms SurfaceScope60.inside
#print axioms SurfaceScope60.actual
#print axioms SurfaceScope60.absent
