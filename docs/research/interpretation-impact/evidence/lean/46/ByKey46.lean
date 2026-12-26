import Release46
namespace ByKey46
open Evidence45 Synthesis44 Cut45 Bridge42 Source42 Link41 Source40 Cert40 Text31 Env41
variable {A K W X Q T J Z : Type} [DecidableEq K] (d : File A K)

def compact : File K K := ⟨id,d.rows.map (fun y => (d.key y.1,y.2))⟩
def negatives := (d.rows.filter (fun y => !y.2)).map (fun y => d.key y.1)
def allOn (r : A → Prop) (k : K) := ∀ x, d.key x = k → r x
def someOn (r : A → Prop) (k : K) := ∃ x, d.key x = k ∧ r x

theorem transfer (b : Bool) (x : A) :
    seen (compact d) b (d.key x) = true ↔ seen d b x = true := by
  rw [seenIff,seenIff]
  constructor
  · rintro ⟨y,m,e,t⟩
    obtain ⟨z,h,rfl⟩ := List.mem_map.mp m
    exact ⟨z,h,e,t⟩
  · rintro ⟨y,m,e,t⟩
    exact ⟨(d.key y.1,y.2), List.mem_map.mpr ⟨y,m,rfl⟩,e,t⟩

theorem member (x : A) :
    d.key x ∈ negatives d ↔ seen d false x = true := by
  rw [seenIff]
  constructor
  · intro h
    obtain ⟨y,f,e⟩ := List.mem_map.mp h
    obtain ⟨m,b⟩ := List.mem_filter.mp f
    exact ⟨y,m,e.symm,by simpa using b⟩
  · rintro ⟨y,m,e,b⟩
    exact List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨m,by simp [b]⟩,e.symm⟩

variable (a : K) (p : List (F K)) (r permit : A → Prop)
theorem listIff (xs : List K) :
    splitTest (compact d) xs a p (allOn d r) ↔
      ∀ x, ¬r x → d.key x ∈ xs ∧ seen d false x = true := by
  rw [concrete]
  constructor
  · intro h x n
    have q := h (d.key x) (fun v => n (v x rfl))
    exact ⟨q.1,(transfer d false x).mp q.2⟩
  · intro h k n
    obtain ⟨x,b⟩ := Classical.not_forall.mp n
    have eq : d.key x = k := Classical.byContradiction fun ne => b fun e => (ne e).elim
    subst k
    have q := h x (fun y => b fun _ => y)
    exact ⟨q.1,(transfer d false x).mpr q.2⟩

def certificate :=
    splitTest (compact d) (negatives d) a p (allOn d r) ∧
      ∀ k, someOn d permit k → seen (compact d) true k = true

theorem exactKeys {t : A → Prop} (trust : matchesFile d t) :
    certificate d a p r permit ↔ ∀ u, matchesFile d u →
      (∀ x, u x → r x) ∧ (∀ x, permit x → u x) := by
  have eq : (∀ k, someOn d permit k → seen (compact d) true k = true) ↔
      ∀ x, permit x → seen d true x = true := by
    constructor
    · exact fun h x b => (transfer d true x).mp (h _ ⟨x,rfl,b⟩)
    · rintro h _ ⟨x,rfl,b⟩
      exact (transfer d true x).mpr (h x b)
  rw [certificate,listIff,eq,← exactO6 d trust permit]
  simp only [member,and_self]
  rw [← exactO5 d trust r]
  exact ⟨fun h u m => ⟨h.1 u m,h.2 u m⟩,
    fun h => ⟨fun u m => (h u m).1,fun u m => (h u m).2⟩⟩

omit [DecidableEq K] in
theorem useForAnswers [DecidableEq Z] (p : Panel X Q) (law : W → Prop) (code : W → X)
    (target : W → Head → Prop) (front : X → Front T K J)
    (facts : W → J → Prop) (bits : X → J → Bool)
    (e : Evidence p law code)
    (atom : ∀ w, law w → ∀ j, bits (code w) j = true ↔ facts w j)
    (file : File (W × Head) Z) (trust : matchesFile file (scope law target))
    (anchor : Z) (pool : List (F Z))
    (test : certificate file anchor pool (report code front facts)
      (fun x => law x.1 ∧ code x.1 ∈ p.seed ∧ report code front facts x))
    (done : pending (emit (fun x => result (front x) (bits x)) p.seed)
      (emit (fun x => result (front x) (bits x)) (Cert40.hi p)) = []) :
    feasible (book (build anchor (marks (compact file) (negatives file)))) ∧
    ∀ a, (∃ w, law w ∧ target w a) ↔ a ∈ emit (fun x => result (front x) (bits x)) p.seed := by
  have q := (ByKey46.exactKeys file anchor pool _ _ trust).mp test _ trust
  refine ⟨(survives _ _).mpr ⟨_,possible _ _⟩,?_⟩
  exact Source40.endToEnd p law code target front facts bits e atom
    (fun w h l m => q.1 (w,h) ⟨l,m⟩)
    (fun w h l m b => (q.2 (w,h) ⟨l,m,b⟩).2) done

/-- An infinite family with infinitely many omissions and a single negative key. -/
def parity : File Nat Bool := ⟨fun n => decide (n%2=0),[(0,true),(1,false)]⟩
theorem infinite (p : List (F Bool)) :
    certificate parity true p (fun n => n%2=0) (fun n => n%2=0) ∧
      ∀ xs : List Nat, ¬splitTest parity xs 0 [] (fun n => n%2=0) := by
  constructor
  · rw [certificate,listIff]
    constructor
    · intro x n
      simp [parity,negatives,seen,n]
    · rintro _ ⟨x,rfl,h⟩
      exact (transfer _ _ _).mpr (by simp [parity,seen,h])
  · intro xs hx
    let m := xs.sum * 2 + 1
    have odd : ¬m % 2 = 0 := by unfold m; omega
    have b := ((Cut45.concrete _ _ _ _ _).mp hx m odd).1
    have le : ∀ l : List Nat, m ∈ l → m ≤ l.sum := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih =>
        simp only [List.mem_cons,List.sum_cons]
        rintro (e|i)
        · omega
        · have := ih i; omega
    have := le xs b
    unfold m at this
    omega
end ByKey46

#print axioms ByKey46.transfer
#print axioms ByKey46.member
#print axioms ByKey46.listIff
#print axioms ByKey46.exactKeys
#print axioms ByKey46.useForAnswers
#print axioms ByKey46.infinite
