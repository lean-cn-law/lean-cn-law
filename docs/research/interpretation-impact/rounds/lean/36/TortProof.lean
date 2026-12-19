namespace Tort36
open Applications36 FCA36 Inquiry36 Family36 Bundle36

inductive Mode where
  | source | omitIntent | omitGross | omitBoth | omitRisk
deriving DecidableEq
open Mode

def pool := [source,omitIntent,omitGross,omitBoth,omitRisk]
def obs (m : Mode) (f : Facts) : Bool :=
  let (v,r,p,i,g) := f
  match m with
  | source => exempt v r p i g
  | omitIntent => exempt v r p false g
  | omitGross => exempt v r p i false
  | omitBoth => exempt v r p false false
  | omitRisk => exempt v true p i g
abbrev row (m : Mode) (f : Facts) := obs m f = true
def old (t : Row Facts) := t = row omitIntent ∨ t = row omitGross
def plus (t : Row Facts) := old t ∨ t = row source

theorem meetIdentity (x : Facts) : row source x ↔ row omitIntent x ∧ row omitGross x := by
  obtain ⟨v,r,p,i,g⟩ := x
  cases v <;> cases r <;> cases p <;> cases i <;> cases g <;> decide

theorem sameTheory (x : Row Facts) (a : Facts) :
    impl old x a ↔ impl plus x a := by
  constructor
  · intro h t ht sub
    rcases ht with k|rfl
    · exact h t k sub
    · exact (meetIdentity a).mpr ⟨h _ (Or.inl rfl) (fun u m => ((meetIdentity u).mp (sub u m)).1),
        h _ (Or.inr rfl) (fun u m => ((meetIdentity u).mp (sub u m)).2)⟩
  · exact fun h t ht => h t (Or.inl ht)

def iOnly : Facts := (true,true,true,true,false)
def gOnly : Facts := (true,true,true,false,true)
def lowRisk : Facts := (true,false,true,false,false)
def probes := [iOnly,gOnly,lowRisk]

theorem pairGap :
    (∃ t, plus t ∧ ¬t iOnly ∧ ¬t gOnly) ∧ ¬∃ t, old t ∧ ¬t iOnly ∧ ¬t gOnly := by
  constructor
  · exact ⟨row source,Or.inr rfl,by decide,by decide⟩
  · rintro ⟨_,(rfl|rfl),i,g⟩
    · exact i (by decide)
    · exact g (by decide)

theorem signature (u w : Mode) :
    (∀ x ∈ probes, obs u x = obs w x) → u = w := by
  intro h
  have i := h iOnly (by simp [probes])
  have g := h gOnly (by simp [probes])
  have l := h lowRisk (by simp [probes])
  have sep : ∀ a b : Mode,
      obs a iOnly = obs b iOnly → obs a gOnly = obs b gOnly →
      obs a lowRisk = obs b lowRisk → a = b := by
    intro a b
    cases a <;> cases b <;> decide
  exact sep _ _ i g l

theorem intentOnly (x : Facts) :
    obs omitIntent x ≠ obs source x ↔ x = iOnly := by
  obtain ⟨v,r,p,i,g⟩ := x
  cases v <;> cases r <;> cases p <;> cases i <;> cases g <;> decide
theorem grossOnly (x : Facts) :
    obs omitGross x ≠ obs source x ↔ x = gOnly := by
  obtain ⟨v,r,p,i,g⟩ := x
  cases v <;> cases r <;> cases p <;> cases i <;> cases g <;> decide
theorem riskOnly (x : Facts) :
    obs omitRisk x ≠ obs source x ↔ x = lowRisk := by
  obtain ⟨v,r,p,i,g⟩ := x
  cases v <;> cases r <;> cases p <;> cases i <;> cases g <;> decide

theorem required (k : Nat) (ok : teaches pool obs k) : 3 ≤ k := by
  obtain ⟨xs,size,unique⟩ := ok source (by simp [pool])
  have need : ∀ t ∈ pool, t ≠ source → ∀ y : Facts,
      (∀ x, obs t x ≠ obs source x ↔ x = y) → y ∈ xs := by
    intro t ht ne y loc
    apply Classical.byContradiction
    intro absent
    apply ne
    apply unique t ht
    intro x hx
    apply Classical.byContradiction
    intro diff
    exact absent (((loc _).mp diff) ▸ hx)
  have incl : probes ⊆ xs := by
    intro x m
    simp only [probes,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact need omitIntent (by simp [pool]) (by decide) _ intentOnly
    · exact need omitGross (by simp [pool]) (by decide) _ grossOnly
    · exact need omitRisk (by simp [pool]) (by decide) _ riskOnly
  exact Nat.le_trans ((show probes.Nodup by decide).length_le_of_subset incl) size

theorem exactBudget (k n : Nat) :
    Can (reply (matchesAll obs k)) id n (World pool) ↔ 3 ≤ k ∧ 5 ≤ n := by
  constructor
  · intro win
    exact ⟨required k ((threshold pool obs k).mp ⟨n,win⟩),minimum _ _ _ (by decide) win⟩
  · rintro ⟨width,budget⟩
    have teach : teaches pool obs k :=
      fun t _ => ⟨probes,width,fun u _ => signature u t⟩
    have enough5 : Can (reply (matchesAll obs k)) id 5 (World pool) := by
      obtain ⟨_,win⟩ := (threshold pool obs k).mpr teach
      obtain ⟨_,_,p⟩ := privatePath _ _ _ win
      refine enough pool (matchesAll obs k) ?_
      intro t ht
      obtain ⟨q,_,h⟩ := p t ht
      exact ⟨q,h⟩
    have more : ∀ a b : Nat, a ≤ b → ∀ s, Can (reply (matchesAll obs k)) id a s →
        Can (reply (matchesAll obs k)) id b s := by
      intro a
      induction a with
      | zero => exact fun b _ s h => early _ _ _ _ h
      | succ a ih =>
        intro b le s w
        cases b with
        | zero => omega
        | succ b =>
          rcases w with done|⟨q,f⟩
          · exact Or.inl done
          · exact Or.inr ⟨q,fun r => ih b (by omega) _ (f r)⟩
    exact more _ _ budget _ enough5

theorem restricted (x : Facts) (hr : x.2.1 = true) :
    obs source x = obs omitRisk x := by
  obtain ⟨v,r,p,i,g⟩ := x
  change r = true at hr
  subst r
  rfl
end Tort36

#print axioms Tort36.meetIdentity
#print axioms Tort36.sameTheory
#print axioms Tort36.pairGap
#print axioms Tort36.signature
#print axioms Tort36.intentOnly
#print axioms Tort36.grossOnly
#print axioms Tort36.riskOnly
#print axioms Tort36.required
#print axioms Tort36.exactBudget
#print axioms Tort36.restricted
