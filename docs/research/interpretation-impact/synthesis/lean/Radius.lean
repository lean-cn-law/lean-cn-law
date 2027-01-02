import Portfolio
import Availability

/- Direction matters. Here we invert a fixed, already observed transcript,
   not decode every possible pair of corrupt transcripts. Only ONE set of
   at most k failed sources must explain the violations on a proposed row. -/
namespace S5Source
open S5 S5Block S4Menu Pool52
variable {W E I : Type} (rows : List W) (roots : List I) (k : Nat)
    (dep : I → E → Bool) (allow : E → W → Bool) (s : List E) (x : W)
def masks := (choices roots).filter fun r => decide (r.length ≤ k)
def book : Book W E (List I) :=
  ⟨rows, masks roots k, fun h e => !S4Loss.off dep h e, allow⟩
def violations := s.filter fun e => !allow e x
def blame := hits (violations allow s x) (fun e i => dep i e)
def costOne (_ : I) := 1
def threshold := solve (violations allow s x) (fun e i => dep i e) costOne roots

theorem ones (l : List I) : total costOne l = l.length := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp only [total,costOne,ih,List.length_cons];omega

theorem off (h : List I) (e : E) :
    S4Loss.off dep h e = true ↔ Groups48.hit (fun i a => dep i a = true) h e := by
  simp [Groups48.hit,S4Loss.off,List.any_eq_true]

theorem blame_iff (h : List I) :
    blame dep allow s x h ↔
      ∀ e ∈ s, S4Loss.off dep h e = false → allow e x = true := by
  constructor
  · intro l e m o
    cases t : allow e x with
    | true => rfl
    | false =>
      obtain ⟨i,a,b⟩ := l e (List.mem_filter.mpr ⟨m,by simp [t]⟩)
      have z := (off dep h e).mpr ⟨i,a,b⟩
      simp [o] at z
  · intro l e m
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    cases o : S4Loss.off dep h e with
    | false => simp [l e a o] at b
    | true => exact (off dep h e).mp o

theorem normalized (h : List I) (sub : h ⊆ roots)
    (size : h.length ≤ k) (win : blame dep allow s x h) :
    ∃ r ∈ masks roots k, blame dep allow s x r := by
  obtain ⟨u,i,v,q⟩ := normal costOne roots h sub
  rw [ones,ones] at q
  refine ⟨u,List.mem_filter.mpr ⟨i,decide_eq_true (Nat.le_trans q size)⟩,?_⟩
  intro e m
  obtain ⟨a,l,d⟩ := win e m
  exact ⟨a,v l,d⟩

theorem may_iff :
    x ∈ (book rows roots k dep allow).live s ↔
      x ∈ rows ∧ ∃ h : List I, h ⊆ roots ∧ h.length ≤ k ∧ blame dep allow s x h := by
  rw [Book.mem]
  constructor
  · rintro ⟨h,m,f,u⟩
    change h ∈ masks roots k at f
    obtain ⟨i,v⟩ := List.mem_filter.mp f
    refine ⟨m,h,origin roots h i,of_decide_eq_true v,(blame_iff ..).mpr ?_⟩
    intro e l o
    exact u e l (by change (!S4Loss.off dep h e) = true; simp [o])
  · rintro ⟨m,h,sub,size,win⟩
    obtain ⟨u,i,p⟩ := normalized roots k dep allow s x h sub size win
    refine ⟨u,m,i,?_⟩
    intro e a v
    change (!S4Loss.off dep u e) = true at v
    exact (blame_iff ..).mp p e a (by simpa using v)

theorem radius {u : List I} (a : threshold roots dep allow s x = some u) :
    u ⊆ roots ∧ blame dep allow s x u ∧
    (∀ v : List I, v ⊆ roots → blame dep allow s x v → u.length ≤ v.length) ∧
    ∀ n : Nat, x ∈ (book rows roots n dep allow).live s ↔ x ∈ rows ∧ u.length ≤ n := by
  obtain ⟨m,w,l⟩ := best _ _ _ _ _ a
  have p : ∀ v : List I, v ⊆ roots → blame dep allow s x v → u.length ≤ v.length := by
    intro v t o
    have y := l v t o
    rwa [ones,ones] at y
  refine ⟨m,w,p,?_⟩
  intro n
  rw [may_iff]
  exact ⟨fun ⟨d,v,sub,i,g⟩ => ⟨d,Nat.le_trans (p v sub g) i⟩,
    fun ⟨d,i⟩ => ⟨d,u,m,i,w⟩⟩

theorem infinity :
    threshold roots dep allow s x = none ↔
      ∃ e ∈ s, allow e x = false ∧ ∀ i ∈ roots, dep i e = false := by
  rw [threshold,no]
  simp [hits,violations]

-- Roots outside the finite directory can be ignored if
-- every dependency in the active set has actually been registered.
theorem closed (ok : ∀ e ∈ s, ∀ i, dep i e = true → i ∈ roots) :
    x ∈ (book rows roots k dep allow).live s ↔
      x ∈ rows ∧ ∃ h : List I, h.length ≤ k ∧ blame dep allow s x h := by
  classical
  rw [may_iff]
  constructor
  · exact fun ⟨m,h,_,l,w⟩ => ⟨m,h,l,w⟩
  · rintro ⟨d,h,q,w⟩
    let r := h.filter fun i => decide (i ∈ roots)
    refine ⟨d,r,fun _ m => of_decide_eq_true (List.mem_filter.mp m).2,
      Nat.le_trans (List.length_filter_le ..) q,?_⟩
    intro e m
    obtain ⟨i,t,j⟩ := w e m
    exact ⟨i,List.mem_filter.mpr ⟨t,decide_eq_true (ok e (List.mem_filter.mp m).1 i j)⟩,j⟩

theorem more (n : Nat) (u : k ≤ n) :
    (book rows roots k dep allow).live s ⊆ (book rows roots n dep allow).live s := by
  intro w t
  obtain ⟨m,h,l,q,g⟩ := (may_iff ..).mp t
  exact (may_iff ..).mpr ⟨m,h,l,Nat.le_trans q u,g⟩

end S5Source
