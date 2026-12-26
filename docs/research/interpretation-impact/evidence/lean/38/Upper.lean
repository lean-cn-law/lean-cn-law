namespace Upper38
variable {W X V G Q : Type}

/-- Profiles live in an open type X, with a scope predicate explicitly justified.
Every clean constraint must have a witness in the SAME world. -/
def bound (scope : X → Prop) (allows : Q → X → Prop)
    (fault : (Q → Prop) → Prop) (x : X) :=
  scope x ∧ ∃ b, fault b ∧ ∀ q, ¬b q → allows q x

def covers (p : W → Prop) (code : W → X) (u : X → Prop) :=
  ∀ w, p w → u (code w)

theorem sound (p : W → Prop) (code : W → X) (scope : X → Prop)
    (a : Q → X → Prop) (f : (Q → Prop) → Prop)
    (inScope : ∀ w, p w → scope (code w))
    (licensed : ∀ w, p w → ∃ b, f b ∧ ∀ q, ¬b q → a q (code w)) :
    covers p code (bound scope a f) :=
  fun w t => ⟨inScope w t,licensed w t⟩

/-- Least envelope valid for every population consistent with the declared constraints. -/
theorem least (scope : X → Prop) (a : Q → X → Prop)
    (f : (Q → Prop) → Prop) (u : X → Prop) :
    (∀ p : X → Prop, (∀ x, p x → scope x) →
      (∀ x, p x → ∃ b, f b ∧ ∀ q, ¬b q → a q x) → ∀ x, p x → u x) ↔
    ∀ x, bound scope a f x → u x := by
  constructor
  · intro alg
    exact alg (bound scope a f) (fun _ z => z.1) (fun _ z => z.2)
  · exact fun inc _ dom src x hx => inc x ⟨dom x hx,src x hx⟩

theorem reject (scope : X → Prop) (a : Q → X → Prop)
    (f : (Q → Prop) → Prop) (x : X) (inside : scope x) :
    ¬bound scope a f x ↔ ∀ b, f b → ∃ q, ¬b q ∧ ¬a q x := by
  classical
  constructor
  · intro out b allowed
    apply Classical.byContradiction
    intro no
    exact out ⟨inside,b,allowed,fun q clean =>
      Classical.byContradiction fun ne => no ⟨q,clean,ne⟩⟩
  · rintro refute ⟨_,b,ok,obey⟩
    obtain ⟨q,z,d⟩ := refute b ok
    exact d (obey q z)

/-- A disjunction is within ONE clause; global readings require a shared index. -/
theorem joint (scope : X → Prop) (a : Q → V → X → Prop) (f : (Q → Prop) → Prop)
    (x : X) (h : ∃ v, bound scope (fun q => a q v) f x) :
    bound scope (fun q y => ∃ v, a q v y) f x := by
  obtain ⟨v,d,b,ok,t⟩ := h
  exact ⟨d,b,ok,fun q c => ⟨v,t q c⟩⟩

theorem noSplicing :
    (∀ q : Bool, ∃ v : Bool, v = q) ∧ ¬∃ v : Bool, ∀ q : Bool, v = q :=
  ⟨fun q => ⟨q,rfl⟩,fun ⟨_,h⟩ => Bool.false_ne_true ((h false).symm.trans (h true))⟩

theorem relax (scope d : X → Prop) (a c : Q → X → Prop) (f k : (Q → Prop) → Prop)
    (dom : ∀ x, scope x → d x) (weaker : ∀ q x, a q x → c q x)
    (enlarge : ∀ b, f b → ∃ z, k z ∧ ∀ q, b q → z q)
    (x : X) (w : bound scope a f x) : bound d c k x := by
  obtain ⟨u,b,t,h⟩ := w
  obtain ⟨z,l,sub⟩ := enlarge b t
  exact ⟨dom x u,z,l,fun q clean => weaker q x (h q (fun m => clean (sub q m)))⟩

/-- Positive triggers imply a particular effect. Explicit exceptions rule out
only that effect. Neither rule closes the remaining region by default. -/
def legal (pos neg : X → Prop) (v : X → Prop) :=
  (∀ x, pos x → v x) ∧ (∀ x, neg x → ¬v x)

theorem twoExtremes (pos neg : X → Prop) (ok : ∀ x, pos x → ¬neg x) :
    legal pos neg pos ∧ legal pos neg (fun x => ¬neg x) :=
  ⟨⟨fun _ h => h,fun x no yes => ok x yes no⟩,⟨ok,fun _ no h => h no⟩⟩

theorem openGap (pos neg : X → Prop) (ok : ∀ x, pos x → ¬neg x) (x : X) :
    ((∃ v, legal pos neg v ∧ v x) ↔ ¬neg x) ∧
    ((∀ v, legal pos neg v → v x) ↔ pos x) := by
  have pair := twoExtremes pos neg ok
  exact ⟨⟨fun ⟨_,h,t⟩ no => h.2 x no t,fun h => ⟨_,pair.2,h⟩⟩,
         ⟨fun h => h pos pair.1,fun t _ good => good.1 x t⟩⟩

theorem canClose (pos neg : X → Prop) (ok : ∀ x, pos x → ¬neg x) :
    (∀ v u, legal pos neg v → legal pos neg u → ∀ x, v x ↔ u x) ↔
      ∀ x, pos x ∨ neg x := by
  classical
  constructor
  · intro single x
    by_cases n : neg x
    · exact .inr n
    · have a := twoExtremes pos neg ok
      exact .inl ((single _ _ a.1 a.2 x).mpr n)
  · intro all v u l r x
    rcases all x with p|n
    · exact ⟨fun _ => r.1 x p,fun _ => l.1 x p⟩
    · exact ⟨fun h => (l.2 x n h).elim,fun h => (r.2 x n h).elim⟩

def answer (s : X → Prop) (emit : X → G → Prop) (y : G) := ∃ x, s x ∧ emit x y
theorem sandwich (t : W → Prop) (code : W → X) (u : X → Prop)
    (r : W → G → Prop) (over : X → G → Prop) (lo : G → Prop)
    (witness : ∀ y, lo y → answer t r y) (cov : covers t code u)
    (simulation : ∀ w y, t w → r w y → over (code w) y)
    (close : ∀ y, answer u over y → lo y) : ∀ y, answer t r y ↔ lo y := by
  intro y
  constructor
  · rintro ⟨w,good,out⟩
    exact close y ⟨code w,cov w good,simulation w y good out⟩
  · exact witness y

/-- If every possible fault pattern is considered, exactly the profiles explainable
by some report-compatible world are retained. The universe is not a model list. -/
theorem observationBridge (s : X → Prop) (f : X → Q → V) (live : Q → Prop)
    (fault : (Q → Prop) → Prop) (y : Q → V) (x : X) :
    bound s (fun q z => live q → y q = f z q) fault x ↔
    s x ∧ Fault38.possible f live (fun _ => fault) x y := by
  constructor
  · rintro ⟨t,b,ok,g⟩
    exact ⟨t,b,ok,fun q u z => g q z u⟩
  · rintro ⟨t,b,ok,g⟩
    exact ⟨t,b,ok,fun q z u => g q u z⟩
end Upper38

#print axioms Upper38.sound
#print axioms Upper38.least
#print axioms Upper38.reject
#print axioms Upper38.joint
#print axioms Upper38.noSplicing
#print axioms Upper38.relax
#print axioms Upper38.twoExtremes
#print axioms Upper38.openGap
#print axioms Upper38.canClose
#print axioms Upper38.sandwich
#print axioms Upper38.observationBridge
