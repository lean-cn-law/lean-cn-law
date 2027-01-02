namespace Gen24
open Trace24 PR23
abbrev Q := Nat → Bool
def pos (n : Nat) := 0 < n
def upward (q : Q) := ∀ n m, 0 < n → n ≤ m → q n = true → q m = true
def jump (q : Q) (t : Nat) :=
  0 < t ∧ q t = true ∧ ∀ n, 0 < n → n < t → q n = false

theorem first (q : Q) (up : upward q) (k : Nat) (kpos : 0 < k) (top : q k = true) :
    ∃ t, t ≤ k ∧ jump q t := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 0 < k ∧ q k = true
    · obtain ⟨t,a,b⟩ := ih h.1 h.2
      exact ⟨t,by omega,b⟩
    · refine ⟨k+1,by omega,kpos,top,?_⟩
      intro n p a
      cases g : q n with
      | false => rfl
      | true => exact False.elim (h ⟨by omega,up n k p (by omega) g⟩)

theorem normal (q : Q) (up : upward q) (t : Nat) (j : jump q t) :
    agrees pos q (answer t) := by
  intro x px
  change 0 < x at px
  by_cases a : t ≤ x
  · simp [answer,a,up t x j.1 a j.2.1]
  · simp [answer,a,j.2.2 x px (by omega)]

theorem identifies {t u : Nat} (ht : 0 < t) (hu : 0 < u)
    (e : agrees pos (answer t) (answer u)) : t = u := by
  by_cases a : t < u
  · exact False.elim (separation t u a (e t ht))
  by_cases b : u < t
  · exact False.elim (separation u t b (e u hu).symm)
  omega

abbrev Step := Nat × Nat
abbrev Obs := Bool × Nat
def target (x : Obs) := pos x.2
def trace (p : Step) (x : Obs) := if x.1 then answer p.2 x.2 else answer p.1 x.2
def pool (m n : Nat) (ok : Step → Bool) :=
  ((List.range m).flatMap fun i => (List.range n).map fun j => (i+1,j+1)).filter ok
theorem listed (m n : Nat) (ok : Step → Bool) (p : Step) :
    p ∈ pool m n ok ↔
      0 < p.1 ∧ p.1 ≤ m ∧ 0 < p.2 ∧ p.2 ≤ n ∧ ok p = true := by
  rcases p with ⟨a,b⟩
  simp only [pool,List.mem_filter,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i,u,j,v,rfl,rfl⟩,h⟩
    exact ⟨by omega,by omega,by omega,by omega,h⟩
  · rintro ⟨x,y,z,w,h⟩
    exact ⟨⟨a-1,by omega,b-1,by omega,by omega,by omega⟩,h⟩

-- Cross-version feasibility is a separately supplied constraint on the actual first true facts.
def legal (m n : Nat) (ok : Step → Bool) (f : Obs → Bool) :=
  let a := fun i => f (false,i)
  let b := fun i => f (true,i)
  0 < m ∧ 0 < n ∧ upward a ∧ upward b ∧ a m = true ∧ b n = true ∧
  ∀ i j, jump a i → jump b j → ok (i,j) = true

theorem generated (m n : Nat) (ok : Step → Bool) (f : Obs → Bool) (h : legal m n ok f) :
    fits target f ((pool m n ok).map trace) := by
  rcases h with ⟨pm,pn,ua,ub,ta,tb,link⟩
  obtain ⟨i,hi,ji⟩ := first _ ua m pm ta
  obtain ⟨j,hj,jj⟩ := first _ ub n pn tb
  have item : (i,j) ∈ pool m n ok := (listed ..).mpr ⟨ji.1,hi,jj.1,hj,link i j ji jj⟩
  refine ⟨trace (i,j),List.mem_map.mpr ⟨_,item,rfl⟩,?_⟩
  rintro ⟨_|_,x⟩ px
  · exact normal _ ua i ji x px
  · exact normal _ ub j jj x px

theorem monotone (t : Nat) : upward (answer t) := by
  intro x y _ le
  simp only [answer,decide_eq_true_eq]
  exact fun h => Nat.le_trans h le

theorem determines {t i : Nat} (p : 0 < t) (h : jump (answer t) i) : i = t := by
  have a : t ≤ i := of_decide_eq_true h.2.1
  by_cases k : t < i
  · have c := h.2.2 t p k
    simp [answer] at c
  omega

theorem sound (m n : Nat) (ok : Step → Bool) (p : Step) (h : p ∈ pool m n ok) :
    legal m n ok (trace p) := by
  rcases p with ⟨a,b⟩
  obtain ⟨pa,ma,pb,nb,q⟩ := (listed m n ok _).mp h
  change 0 < a at pa
  change 0 < b at pb
  change a ≤ m at ma
  change b ≤ n at nb
  refine ⟨by omega,by omega,monotone a,monotone b,decide_eq_true ma,decide_eq_true nb,?_⟩
  intro i j u v
  rw [determines pa u,determines pb v]
  exact q

theorem pairUnique (p q : Step) (hp : 0 < p.1 ∧ 0 < p.2) (hq : 0 < q.1 ∧ 0 < q.2)
    (e : agrees target (trace p) (trace q)) : p = q :=
  Prod.ext (identifies hp.1 hq.1 (fun n a => e (false,n) a))
    (identifies hp.2 hq.2 (fun n a => e (true,n) a))

theorem exactPairs (m n : Nat) (a b : Step → Bool) :
    same target ((pool m n a).map trace) ((pool m n b).map trace) ↔
    ∀ p, p ∈ pool m n a ↔ p ∈ pool m n b := by
  have one : ∀ c d, incl target ((pool m n c).map trace) ((pool m n d).map trace) ↔
      ∀ p ∈ pool m n c, p ∈ pool m n d := by
    intro c d
    constructor
    · intro h p i
      obtain ⟨f,u,e⟩ := h (trace p) (List.mem_map.mpr ⟨_,i,rfl⟩)
      obtain ⟨q,j,rfl⟩ := List.mem_map.mp u
      have l := (listed ..).mp i
      have r := (listed ..).mp j
      exact (pairUnique p q ⟨l.1,l.2.2.1⟩ ⟨r.1,r.2.2.1⟩ e).symm ▸ j
    · intro h f i
      obtain ⟨p,j,rfl⟩ := List.mem_map.mp i
      exact ⟨trace p,List.mem_map.mpr ⟨_,h p j,rfl⟩,fun _ _ => rfl⟩
  rw [same,one,one]
  exact ⟨fun h p => ⟨h.1 p,h.2 p⟩,fun h => ⟨fun p => (h p).mp,fun p => (h p).mpr⟩⟩
end Gen24

#print axioms Gen24.first
#print axioms Gen24.normal
#print axioms Gen24.identifies
#print axioms Gen24.listed
#print axioms Gen24.generated
#print axioms Gen24.monotone
#print axioms Gen24.determines
#print axioms Gen24.sound
#print axioms Gen24.pairUnique
#print axioms Gen24.exactPairs
