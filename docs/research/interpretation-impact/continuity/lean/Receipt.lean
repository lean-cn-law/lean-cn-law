import Origin
namespace Receipt
open Supports Chronicle HistoryWindow
variable {R N T : Type}
-- The identity r must carry the scope, claim, edition and original grant.
-- Only event effects in the chosen window and time count.
def stamp (withdraws : T → R → Prop) (x : T) : Event R :=
  (fun r => ¬ withdraws x r,fun _ => False)
def recorded (withdraws : T → R → Prop) (docs : List T) (r : R) :=
  ∃ x ∈ docs, withdraws x r

theorem seen (wd : T → R → Prop) (docs : List T) :
    deaths (docs.map (stamp wd)) = recorded wd docs := by
  funext r
  apply propext
  constructor
  · rintro ⟨e,m,h⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact ⟨x,hx,Classical.byContradiction h⟩
  · rintro ⟨x,m,h⟩
    exact ⟨stamp wd x,List.mem_map.mpr ⟨x,m,rfl⟩,fun q => q h⟩

-- Distinct evidence representations are permitted. Authenticity and completeness
-- are needed only on the footprint being claimed, not for every possible event.
def exactOn (observed : R → Prop) (d : R → Prop) (es : List (Event R)) :=
  (∀ r, observed r → d r → deaths es r) ∧ (∀ r, observed r → deaths es r → d r)

theorem split (observed d : R → Prop) (es : List (Event R)) :
    exactOn observed d es ↔ consistent observed d es := by
  exact ⟨fun h r u => ⟨h.2 r u,h.1 r u⟩,
    fun h => ⟨fun r u => (h r u).2,fun r u => (h r u).1⟩⟩

-- One event in a verified slice suffices for a loss. Other slices need not be known.
theorem anchorOne (src : Nat → Event R) (a len : Nat) (xs : List (Nat × Event R))
    (ok : linked src a (a+len) xs) (i : Nat) (e : Event R)
    (u : (i,e) ∈ fetch src a len) (r : R) (v : ¬ e.1 r) :
    deaths (xs.map Prod.snd) r := by
  rw [(anchored src a len xs).mp ok]
  exact ⟨e,List.mem_map.mpr ⟨(i,e),u,rfl⟩,v⟩

variable (g : Net R N) (init : R → Prop) (n : N)
-- Negative certificate requires true adverse events but no absence guarantee.
theorem reject (d : R → Prop) (es : List (Event R))
    (auth : ∀ r, d r → deaths es r) (cut : Cut g init d n) :
    ¬Valid g (retained init es) n := by
  apply (propagate g init es n).2
  intro t sub ok
  obtain ⟨r,h,e⟩ := cut t sub ok
  exact ⟨r,h,auth r e⟩

-- Conversely, absence of an adverse event needs complete search over that path.
theorem accept (observed d : R → Prop) (es : List (Event R))
    (complete : ∀ r, observed r → deaths es r → d r)
    (ok : Valid g (fun r => init r ∧ observed r ∧ ¬d r) n) :
    Valid g (retained init es) n := by
  apply (original g init n _).2
  exact enlarge g (b := live init (deaths es))
    (fun r p => ⟨p.1,fun v => p.2.2 (complete r p.2.1 v)⟩) ok

-- Strong minimality relative to all histories consistent with observations.
def determines (obs d : R → Prop) :=
  ∀ a b, exactOn obs d a → exactOn obs d b →
    (Valid g (retained init a) n ↔ Valid g (retained init b) n)

theorem certificate (obs d : R → Prop) :
    determines g init n obs d ↔
      Valid g (fun r => init r ∧ obs r ∧ ¬d r) n ∨ Cut g init (fun r => obs r ∧ d r) n := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    obtain ⟨a,b,c,u,x,y⟩ := ambiguity g init n obs d
      (fun z => no (.inl z)) (fun z => no (.inr z))
    exact y ((h a b ((split _ _ _).2 c) ((split _ _ _).2 u)).1 x)
  · intro v a b ha hb
    rcases v with keep|cut
    · exact iff_of_true (accept g init n obs d a ha.2 keep)
        (accept g init n obs d b hb.2 keep)
    · exact iff_of_false (reject g init n _ a (fun r h => ha.1 r h.1 h.2) cut)
        (reject g init n _ b (fun r h => hb.1 r h.1 h.2) cut)

-- Remove a field only if either a complete surviving support or a complete
-- certificate of its loss still exists.
theorem removable (obs d : R → Prop) (x : R) :
    determines g init n (fun r => obs r ∧ r ≠ x) d ↔
      Valid g (fun r => init r ∧ (obs r ∧ r ≠ x) ∧ ¬d r) n ∨
      Cut g init (fun r => (obs r ∧ r ≠ x) ∧ d r) n :=
  certificate g init n _ _

-- Reordering is harmless only for uninterrupted original identity.
theorem permutations (a b : List (Event R)) (h : ∀ e, e ∈ a ↔ e ∈ b) :
    retained init a = retained init b := by
  funext r
  apply propext
  constructor
  · exact fun p => ⟨p.1,fun e m => p.2 e ((h e).2 m)⟩
  · exact fun p => ⟨p.1,fun e m => p.2 e ((h e).1 m)⟩

theorem orderMatters :
    ∃ a b : List (Event Unit), (∀ e, e ∈ a ↔ e ∈ b) ∧
      retained (fun _ => True) a = retained (fun _ => True) b ∧
      now (fun _ => True) a () ∧ ¬now (fun _ => True) b () := by
  let off := fun _ : Unit => False
  let on := fun _ : Unit => True
  let a := [(off,off),(on,on)]
  let b := [(on,on),(off,off)]
  have h : ∀ e, e ∈ a ↔ e ∈ b := by intro e; simp [a,b,or_comm]
  exact ⟨a,b,h,permutations (fun _ => True) a b h,Or.inl trivial,
    fun u => u.elim id (fun z => z.1)⟩

-- Identical views can never decide different outcomes even when all delivered
-- records are true. This rules out self-certified "no further withdrawal".
theorem indistinguishable {J Y : Type} (domain : J → Prop) (read : J → Y)
    (es : J → List (Event R)) (x y : J) (p : domain x) (q : domain y)
    (eq : read x = read y) (ok : Valid g (retained init (es x)) n)
    (no : ¬ Valid g (retained init (es y)) n) :
    ¬∃ detect : Y → Prop, ∀ j, domain j → (detect (read j) ↔ Valid g (retained init (es j)) n) := by
  rintro ⟨detect,h⟩
  have yes := (h x p).2 ok
  rw [eq] at yes
  exact no ((h y q).1 yes)
end Receipt
