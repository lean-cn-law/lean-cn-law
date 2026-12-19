import Action58
namespace Reason58
variable {W R : Type}

def Report (trigger : W → Bool) (reason : W → R) (w : W) : Option R :=
  if trigger w then some (reason w) else none

def Hidden (possible : W → Prop) (trigger : W → Bool) (reason : W → R) :=
  (∀ x y, possible x → possible y → trigger x = trigger y) ∧
  ∃ x y, possible x ∧ possible y ∧
    Report trigger reason x ≠ Report trigger reason y

theorem hiddenIff (possible : W → Prop) (trigger : W → Bool) (reason : W → R) :
    Hidden possible trigger reason ↔
      (∀ w, possible w → trigger w = true) ∧
       ∃ x y, possible x ∧ possible y ∧ reason x ≠ reason y := by
  constructor
  · rintro ⟨stable,x,y,hx,hy,ne⟩
    have same := stable x y hx hy
    have xt : trigger x = true := by
      cases eq : trigger x with
      | false =>
        have yt : trigger y = false := same.symm.trans eq
        exact False.elim (ne (by simp [Report,eq,yt]))
      | true => rfl
    have yt := same.symm.trans xt
    exact ⟨fun z hz => (stable z x hz hx).trans xt,x,y,hx,hy,
      fun e => ne (by simp [Report,xt,yt,e])⟩
  · rintro ⟨all,x,y,hx,hy,ne⟩
    exact ⟨fun a b ha hb => (all a ha).trans (all b hb).symm,x,y,hx,hy,
      by simpa [Report,all x hx,all y hy] using ne⟩

def fits (record : Option Bool) (value : Bool) := record = none ∨ record = some value
def feasible (h : Option Bool) (p : W → Prop) (z : Bool × W) := fits h z.1 ∧ p z.2
def trigger (l r : W → Bool) (z : Bool × W) := if z.1 then r z.2 else l z.2

-- The two branches share the same feasible domain p. This independence is
-- required only for this factorization, not for hiddenIff.
theorem switched (h : Option Bool) (p : W → Prop) (l r : W → Bool) :
    Hidden (feasible h p) (trigger l r) Prod.fst ↔
    h = none ∧ (∃ w, p w) ∧ ∀ w, p w → l w = true ∧ r w = true := by
  rw [hiddenIff]
  constructor
  · rintro ⟨all,x,y,hx,hy,ne⟩
    have unknown : h = none := by
      rcases hx.1 with h|a
      · exact h
      rcases hy.1 with h|b
      · exact h
      exact False.elim (ne (Option.some.inj (a.symm.trans b)))
    exact ⟨unknown,⟨x.2,hx.2⟩,fun w m =>
      ⟨all (false,w) ⟨.inl unknown,m⟩,all (true,w) ⟨.inl unknown,m⟩⟩⟩
  · rintro ⟨rfl,⟨w,hw⟩,all⟩
    refine ⟨?_,(false,w),(true,w),⟨.inl rfl,hw⟩,⟨.inl rfl,hw⟩,by simp⟩
    rintro ⟨b,v⟩ hv
    cases b
    · exact (all v hv.2).1
    · exact (all v hv.2).2

def permission (d c s u : Option Bool) (x : Bool × Bool × Bool × Bool) :=
  fits d x.1 ∧ fits c x.2.1 ∧ fits s x.2.2.1 ∧ fits u x.2.2.2
def first (x : Bool × Bool × Bool × Bool) := x.1 && x.2.1
def second (x : Bool × Bool × Bool × Bool) := x.2.2.1 && x.2.2.2

theorem asCommittee (h d c s u : Bool) :
    trigger first second (h,d,c,s,u) = Action58.notify h d c s u := by
  cases h <;> simp [trigger,first,second,Action58.notify]

theorem maybe (q : Option Bool) : fits q (q.getD false) ∧
    ((q.getD false) = true ↔ q = some true) := by
  cases q with
  | none => simp [fits]
  | some v => cases v <;> simp [fits]

theorem k20 (h d c s u : Option Bool) :
    Hidden (feasible h (permission d c s u)) (trigger first second) Prod.fst ↔
    h = none ∧ d = some true ∧ c = some true ∧ s = some true ∧ u = some true := by
  rw [switched]
  let w := (d.getD false,c.getD false,s.getD false,u.getD false)
  have ex : permission d c s u w :=
    ⟨(maybe d).1,(maybe c).1,(maybe s).1,(maybe u).1⟩
  constructor
  · rintro ⟨eq,_,all⟩
    obtain ⟨l,r⟩ := all w ex
    obtain ⟨dt,ct⟩ := Bool.and_eq_true_iff.mp l
    obtain ⟨st,ut⟩ := Bool.and_eq_true_iff.mp r
    exact ⟨eq,(maybe d).2.mp dt,(maybe c).2.mp ct,(maybe s).2.mp st,(maybe u).2.mp ut⟩
  · rintro ⟨eq,rfl,rfl,rfl,rfl⟩
    refine ⟨eq,⟨w,ex⟩,?_⟩
    rintro ⟨a,b,e,f⟩ m
    simp [permission,fits] at m
    obtain ⟨ha,hb,he,hf⟩ := m
    simp [first,second,ha,hb,he,hf]

-- Correlated feasibility: each branch is uniformly on over its own slice.
theorem dependent :
    Hidden (fun z : Bool × Bool => z.1 = z.2)
      (trigger Bool.not id) Prod.fst ∧ ¬ (∀ w, (!w) = true ∧ id w = true) := by
  constructor
  · rw [hiddenIff]
    refine ⟨?_,(false,false),(true,true),rfl,rfl,by simp⟩
    rintro ⟨a,b⟩ p
    change a = b at p
    subst b
    cases a <;> rfl
  · intro h
    exact Bool.false_ne_true (h false).2
end Reason58
#print axioms Reason58.hiddenIff
#print axioms Reason58.switched
#print axioms Reason58.asCommittee
#print axioms Reason58.maybe
#print axioms Reason58.k20
#print axioms Reason58.dependent
