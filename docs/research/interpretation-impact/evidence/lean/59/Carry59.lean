import Cache59
namespace Carry59
open Surface59 Leaf59 Grammar59 Chart59 Cache59
def extendLang (g : Lang) (sep : Char) : Lang :=
  ⟨g.atomOk,g.signs ++ g.signs.map fun p => (sep :: p.1,p.2)⟩
theorem retains (g : Lang) (sep : Char) :
    Bands59.Weaker g (extendLang g sep) := ⟨fun _ h => h,fun _ m => List.mem_append_left _ m⟩

-- The two input chunks are adjacent in the unmodified source, separated by an observed mark.
def candidates (g : Lang) (c : Char) (left tail : Txt) : List (Txt × Gate) :=
  if c ≠ '，' then [] else g.signs.filter fun a =>
    let r := tail.drop a.1.length
    !a.1.isEmpty && (a.1 ++ r == tail) &&
      !(cached g left).isEmpty && !(cached g r).isEmpty

theorem shift {g : Lang} {i : Nat} {s : Txt} {f : Form} (p : Parses g i s f)
    (j : Nat) : ∃ t, Parses g j s t ∧
        ∀ a ∈ leaves f, ∃ b ∈ leaves t, b.1+i = a.1+j ∧ b.2 = a.2 := by
  induction p generalizing j with
  | one i t hn ha =>
    refine ⟨_,.one j t hn ha,?_⟩
    intro a ma
    have := List.mem_singleton.mp ma
    subst a
    exact ⟨(j,t.length),List.mem_cons_self,Nat.add_comm _ _,rfl⟩
  | two i l s r o p q mo ne _ _ h k =>
    obtain ⟨a,pa,ia⟩ := h j
    obtain ⟨b,pb,ib⟩ := k (j+l.length+s.length)
    refine ⟨_,.two j l s r o a b mo ne pa pb,?_⟩
    intro z mz
    rcases List.mem_append.mp mz with m|m
    · obtain ⟨u,mu,e⟩ := ia z m
      exact ⟨u,List.mem_append_left _ mu,e⟩
    · obtain ⟨u,mu,e,v⟩ := ib z m
      exact ⟨u,List.mem_append_right _ mu,by omega,v⟩

theorem alive (g : Lang) (s : Txt) :
    (cached g s).isEmpty = false ↔ ∃ f, Parses g 0 s f := by
  rw [same,← nonempty]
  simp

theorem joins (g : Lang) (c : Char) (l t s : Txt) (o : Gate) :
    (s,o) ∈ candidates g c l t ↔ c = '，' ∧ (s,o) ∈ g.signs ∧ s ≠ [] ∧
      ∃ r p q, t = s ++ r ∧ Parses g 0 l p ∧ Parses g (l.length+1+s.length) r q := by
  by_cases check : c = '，'
  case neg => simp [candidates,check]
  rw [candidates,ite_eq_right (show ¬c ≠ '，' from fun d => d check)]
  simp only [check,true_and,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
  constructor
  · rintro ⟨ms,⟨⟨ns,eq⟩,hp⟩,hq⟩
    obtain ⟨p,hp⟩ := (alive g l).mp hp
    obtain ⟨q,hq⟩ := (alive g (t.drop s.length)).mp hq
    obtain ⟨r,hr,_⟩ := shift hq (l.length+1+s.length)
    exact ⟨ms,by simpa using ns,_,p,r,eq.symm,hp,hr⟩
  · rintro ⟨ms,ns,r,p,q,rfl,hp,hq⟩
    obtain ⟨v,hv,_⟩ := shift hq 0
    simp [ms,ns,same,(nonempty g l).mpr ⟨p,hp⟩,(nonempty g r).mpr ⟨v,hv⟩]

theorem embed {g : Lang} {c : Char} {l t s : Txt} {o : Gate}
    (m : (s,o) ∈ candidates g c l t) :
    ∃ p q, Parses (extendLang g c) 0 (l ++ (c::t)) (.fork o p q) := by
  obtain ⟨_,ms,_,r,p,q,rfl,hp,hq⟩ := (joins g c l t s o).mp m
  have sign : ((c::s),o) ∈ (extendLang g c).signs :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(s,o),ms,rfl⟩)
  have he : 0 + l.length + (c::s).length = l.length+1+s.length := by simp; omega
  rw [← he] at hq
  exact ⟨p,q,.two 0 l (c::s) r o p q sign (by simp)
    (Bands59.extend (retains g c) hp) (Bands59.extend (retains g c) hq)⟩
end Carry59
#print axioms Carry59.retains
#print axioms Carry59.shift
#print axioms Carry59.alive
#print axioms Carry59.joins
#print axioms Carry59.embed
