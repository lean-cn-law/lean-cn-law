import Four

/- Exact transition for a prior domain and arbitrary extra feasible rows.
   The point of the criterion is not that a real roster satisfies it.
   It is the weakest admission restriction on extensions of THIS core,
   for this threshold, observation menu and objective. -/
namespace S4Front
open S4Menu S4Tree S4Switch Pool52 RuleGauge.Contest S4Four.Doc
abbrev Q := S4Four.Doc
structure W where
  a : Bool
  c : Bool
  d : Bool
  deriving DecidableEq, Repr
def read (w : W) : Q → Bool
  | one => w.a
  | three => w.c
  | four => w.d
def valid (w : W) (j : Nat) :=
  if j = 1 then w.a else if j = 2 then true else if j = 3 then w.c
  else if j = 4 then w.d else false
def actual (w : W) := S3Raw.recalc S4Four.port (valid w)
def event (b : Bool) : Disposal :=
  .upheld (if b then .invalidateReplace else .invalidateRestart)
def shortcut (w : W) := event (if w.a then w.c else w.d)
abbrev rule (w : W) := w.d = true → w.c = true
def menu := S4Four.allDocs

-- One real procurement function on ALL eight possible rows with B fixed.
-- No hypothetical answer from the engineering table is supplied.
theorem model (w : W) :
    actual w = S3Port.run S4Four.port (valid w) ∧
    actual w = event (if w.a then w.c || w.d else w.c && w.d) := by
  refine ⟨congrFun (S3Raw.full_equals_local _) _,?_⟩
  rcases w with ⟨a,c,d⟩
  cases a <;> cases c <;> cases d <;> decide

theorem safe (w : W) : shortcut w = actual w ↔ rule w := by
  rw [(model w).2]
  rcases w with ⟨a,c,d⟩
  cases a <;> cases c <;> cases d <;> decide

def bc : W := ⟨false,true,false⟩
def bcd : W := ⟨false,true,true⟩
def ab : W := ⟨true,false,false⟩
def abc : W := ⟨true,true,false⟩
def bd : W := ⟨false,false,true⟩
def abd : W := ⟨true,false,true⟩

-- The old four states all remain possible. No upper constraint on D.
structure Core (D : List W) : Prop where
  p : bc ∈ D
  q : bcd ∈ D
  r : ab ∈ D
  s : abc ∈ D

theorem prior (x : S4Four.Row) :
    let w : W := ⟨S4Four.read x one,S4Four.read x three,S4Four.read x four⟩
    rule w ∧ actual w = S4Four.out x ∧ ∀ q, read w q = S4Four.read x q := by
  cases x <;> refine ⟨by decide,by decide,?_⟩ <;> intro q <;> cases q <;> decide

theorem pin (D : List W) (x z : W) (q : Q) (m : z ∈ D) (v : actual x ≠ actual z)
    (e : ∀ i : Q, read x i ≠ read z i → i = q) :
    foil read actual D x (fun i => i = q) := ⟨z,m,v,e⟩

theorem needs (D : List W) (k : Core D) (s : List Q) (ok : batch read actual D s) :
    one ∈ s ∧ three ∈ s ∧ four ∈ s := by
  have p := pin D bc abc one k.s (by decide) (by intro i; cases i <;> decide)
  have q := pin D abc ab three k.r (by decide) (by intro i; cases i <;> decide)
  have r := pin D bc bcd four k.q (by decide) (by intro i; cases i <;> decide)
  obtain ⟨_,m,rfl⟩ := force _ _ _ _ _ (ok _ k.p rfl) _ p
  obtain ⟨_,n,rfl⟩ := force _ _ _ _ _ (ok _ k.s rfl) _ q
  obtain ⟨_,a,rfl⟩ := force _ _ _ _ _ (ok _ k.p rfl) _ r
  exact ⟨m,n,a⟩

theorem allOK (D : List W) : batch read actual D menu := by
  rintro ⟨a,b,c⟩ _ _ ⟨d,e,f⟩ _ same
  have e1 : a = d := same one (by decide)
  have e2 : b = e := same three (by decide)
  have e3 : c = f := same four (by decide)
  rw [e1,e2,e3]

theorem fixedPrice (D : List W) (k : Core D) (f : Q → Nat) :
    costed read actual f menu D (fun _ => true) menu := by
  refine ⟨List.Subset.refl _,allOK D,?_⟩
  intro s _ g
  have v := needs D k s g
  exact (S4Four.fixedPrice f).2.2 s
    (by intro q _; cases q <;> decide) ((S4Four.exactFixed _).mpr v)

theorem useful (D : List W) (k : Core D) (h : ∀ w ∈ D, rule w) :
    Conditions read actual D one S4Four.serves := by
  refine ⟨⟨bc,k.p⟩,?_,?_,?_⟩
  · intro b q e
    rw [show q = S4Four.selected b from e]
    cases b <;> decide
  · intro w m v n e q b eq
    rw [← (safe w).mpr (h w m),← (safe v).mpr (h v n)]
    change w.a = v.a at e
    rw [show q = S4Four.selected (read w one) from b] at eq
    unfold shortcut
    rw [← e]
    cases a : w.a <;> simp [read,S4Four.selected,a] at eq ⊢ <;> rw [eq]
  · intro w _
    cases read w one
    · exact ⟨bc,k.p,rfl,
       pin _ _ _ _ k.s (by decide) (by intro i; cases i <;> decide),
       pin _ _ _ four k.q (by decide) (by intro i; cases i <;> decide)⟩
    · exact ⟨abc,k.s,rfl,
       pin _ _ _ _ k.p (by decide) (by intro i; cases i <;> decide),
       pin _ _ _ three k.r (by decide) (by intro i; cases i <;> decide)⟩

theorem short (D : List W) (k : Core D) (h : ∀ w ∈ D, rule w)
    (f : Q → Nat) (n : Nat) :
    wins read actual f menu D n ↔ f one + max (f three) (f four) ≤ n := by
  rw [adaptive _ _ _ _ _ (useful D k h)]
  constructor
  · rintro ⟨_,ok⟩
    obtain ⟨a,_,pa,lb⟩ := ok abc k.s
    obtain ⟨b,_,pb,rb⟩ := ok bc k.p
    rw [show a = three from pa] at lb
    rw [show b = four from pb] at rb
    omega
  · intro p
    refine ⟨by decide,fun w _ => ?_⟩
    cases read w one
    · exact ⟨four,by decide,rfl,by omega⟩
    · exact ⟨three,by decide,rfl,by omega⟩

end S4Front
