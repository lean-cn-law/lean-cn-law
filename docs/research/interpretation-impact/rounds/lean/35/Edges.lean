namespace Scope35
open Forest35
variable {K A : Type}

/-- An opener labels a binary node. A closing marker labels a postfix node. -/
def starts (o : K → Bool) : Tree K → Bool
  | .fork k _ _ => o k
  | _ => false

def check (o c : K → Bool) (want : Bool) : Tree K → Bool
  | .leaf _ => !want
  | .front _ x => !want && check o c false x
  | .back k x => !want && check o c (c k) x
  | .fork k x y => (o k == want) && check o c false x && check o c false y

/-- A local edge constraint, independent of the inherited-state traversal. -/
def edges (o c : K → Bool) : Tree K → Prop
  | .leaf _ => True
  | .front _ x => starts o x = false ∧ edges o c x
  | .back k x => starts o x = c k ∧ edges o c x
  | .fork _ x y => (starts o x = false ∧ edges o c x) ∧ (starts o y = false ∧ edges o c y)

theorem checkExact (o c : K → Bool) (want : Bool) (t : Tree K) :
    check o c want t = true ↔ starts o t = want ∧ edges o c t := by
  induction t generalizing want with
  | leaf => cases want <;> simp [check,edges,starts]
  | front k x ih => cases want <;> simp [check,edges,starts,ih]
  | back k x ih => cases want <;> simp [check,edges,starts,ih]
  | fork k x y ix iy => simp [check,edges,starts,ix,iy,and_assoc]

variable [DecidableEq A]
def build (d : List (Tok K)) (w : Tok K → List A) (s : List A) (o c : K → Bool) :=
  (forest d w s).filter (check o c false)

theorem buildExact (d : List (Tok K)) (w : Tok K → List A) (s : List A) (o c : K → Bool)
    (t : Tree K) :
    t ∈ build d w s o c ↔
      licensed d w s t ∧ starts o t = false ∧ edges o c t := by
  rw [build,List.mem_filter,exactForest,checkExact]

theorem lostIff (d sub : List (Tok K)) (w : Tok K → List A) (s : List A) (o c : K → Bool)
    (t : Tree K) (h : t ∈ build d w s o c) :
    t ∉ build sub w s o c ↔ ∃ z ∈ emit t, z ∉ sub := by
  obtain ⟨⟨all,e⟩,s0,ok⟩ := (buildExact ..).mp h
  constructor
  · intro no
    apply Classical.byContradiction
    intro bad
    exact no ((buildExact ..).mpr ⟨⟨fun z m => ⟨Classical.byContradiction
      (fun miss => bad ⟨z,m,miss⟩),(all z m).2⟩,e⟩,s0,ok⟩)
  · rintro ⟨z,m,miss⟩ found
    exact miss (((buildExact ..).mp found).1.1 z m).1

theorem coverIff (d sub : List (Tok K)) (w : Tok K → List A) (s : List A) (o c : K → Bool) :
    (∀ t ∈ build d w s o c, t ∈ build sub w s o c) ↔
    (∀ t ∈ build d w s o c, ∀ z ∈ emit t, z ∈ sub) := by
  constructor
  · intro h t ht z hz
    exact (((buildExact ..).mp (h t ht)).1.1 z hz).1
  · intro h t ht
    apply Classical.byContradiction
    intro miss
    obtain ⟨z,hz,abs⟩ := (lostIff d sub w s o c t ht).mp miss
    exact abs (h t ht z hz)

end Scope35

namespace Evidence35
variable {T F V : Type}
def atFact (pool : T → Prop) (view : T → F → V) (x : F) (v : V) :=
  ∃ t, pool t ∧ view t x = v

def containsProfile (pool : T → Prop) (view : T → F → V) (D : F → Prop) (p : F → V) :=
  ∃ t, pool t ∧ ∀ x, D x → view t x = p x

theorem sameProfile (small big : T → Prop) (v : T → F → V) (D : F → Prop)
    (sub : ∀ t, small t → big t) :
    (∀ p, containsProfile small v D p ↔ containsProfile big v D p) ↔
    (∀ t, big t → ∃ u, small u ∧ ∀ x, D x → v u x = v t x) := by
  constructor
  · intro h t b
    exact (h (v t)).mpr ⟨t,b,fun _ _ => rfl⟩
  · intro h p
    constructor
    · rintro ⟨u,b,e⟩
      exact ⟨u,sub u b,e⟩
    · rintro ⟨t,b,e⟩
      obtain ⟨u,a,k⟩ := h t b
      exact ⟨u,a,fun x d => (k x d).trans (e x d)⟩

theorem squeeze (lo truePool hi : T → Prop) (v : T → F → V) (D : F → Prop)
    (l : ∀ t, lo t → truePool t) (h : ∀ t, truePool t → hi t)
    (close : ∀ t, hi t → ∃ u, lo u ∧ ∀ x, D x → v u x = v t x) :
    ∀ p, containsProfile lo v D p ↔ containsProfile truePool v D p :=
  (sameProfile lo truePool v D l).mpr fun t ht => close _ (h t ht)

theorem omission (pool : T → Prop) (v : T → F → V) (D : F → Prop) (t : T) :
    ¬containsProfile pool v D (v t) ↔
    ∀ u, pool u → ∃ x, D x ∧ v u x ≠ v t x := by
  constructor
  · intro no u h
    apply Classical.byContradiction
    intro bad
    exact no ⟨u,h,fun x d => Classical.byContradiction fun n => bad ⟨x,d,n⟩⟩
  · rintro h ⟨u,m,e⟩
    obtain ⟨x,d,n⟩ := h _ m
    exact n (e _ d)

theorem noOracle (obs : T → V) (goal : T → Prop) (a b : T)
    (same : obs a = obs b) (yes : goal a) (no : ¬goal b) :
    ¬∃ f : V → Prop, ∀ t, f (obs t) ↔ goal t := by
  rintro ⟨f,h⟩
  exact no ((h b).mp (same ▸ (h a).mpr yes))
end Evidence35

#print axioms Scope35.checkExact
#print axioms Scope35.buildExact
#print axioms Scope35.lostIff
#print axioms Scope35.coverIff
#print axioms Evidence35.sameProfile
#print axioms Evidence35.squeeze
#print axioms Evidence35.omission
#print axioms Evidence35.noOracle
