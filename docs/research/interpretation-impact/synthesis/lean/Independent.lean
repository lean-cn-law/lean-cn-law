import Paint
/- The root-by-root external check. "External" refers to the submitted
   fault catalogue, not to an assumption that all real faults are known. -/
namespace S6
open S5Envelope S5Trust
namespace File
variable {I C E J W : Type} (b : File I)

-- Give each role in a union just one available colour. Equal roles
-- have identical availability, so this choice respects every link.
def pick (p : C → Prop) (c : C) := ∃ h : ∃ t, p t, Classical.choose h = c

theorem join (src : C → I → Prop) (g : ∀ c, b.Cluster (src c)) :
    ∃ f : I → C → Prop, b.Paint f ∧ ∀ i, (∃ c, f i c) ↔ ∃ c, src c i := by
  let opts := fun (i : I) (c : C) => src c i
  have part : ∀ i j, b.Path i j → opts i = opts j := by
    intro i j h
    funext c
    exact propext ⟨(g c).1 i j h,(g c).1 j i (.back h)⟩
  have orig : ∀ i c, pick (opts i) c → src c i := by
    rintro i c ⟨h,rfl⟩
    exact Classical.choose_spec h
  refine ⟨fun i => pick (opts i),⟨?_,?_,?_⟩,?_⟩
  · intro i j c p
    change pick (opts i) c → pick (opts j) c
    rw [part i j p]
    exact id
  · rintro i c d ⟨u,h⟩ ⟨v,q⟩
    exact h.symm.trans q
  · intro i j c a x y
    exact (g c).2 i j a (orig i c x) (orig j c y)
  · intro i
    exact ⟨fun ⟨c,h⟩ => ⟨c,orig i c h⟩,
      fun h => ⟨Classical.choose h,h,rfl⟩⟩

variable (dep : E → I → Prop) (s : E → Prop)
def Covers (lost : E → Prop) :=
  ∃ z, b.Cluster z ∧ ∀ e, s e → lost e → ∃ i, dep e i ∧ z i

theorem emptyCover : b.Covers dep s (fun _ => False) :=
  ⟨fun _ => False,⟨fun _ _ _ a => a,fun _ _ _ a => a.elim⟩,fun _ _ a => a.elim⟩

theorem combine (loss : C → E → Prop) (ok : ∀ c, b.Covers dep s (loss c)) :
    ∃ f : I → C → Prop, b.Paint f ∧ ∀ e, s e → (∃ c, loss c e) → Hit dep f e := by
  let src := fun c => Classical.choose (ok c)
  have f := fun c => Classical.choose_spec (ok c)
  obtain ⟨m,a,u⟩ := b.join src (fun c => (f c).1)
  refine ⟨m,a,?_⟩
  rintro e l ⟨c,h⟩
  obtain ⟨i,d,x⟩ := (f c).2 e l h
  obtain ⟨t,z⟩ := (u i).mpr ⟨c,x⟩
  exact ⟨i,t,d,z⟩

-- The failure of a root simply removes the guarantees for its incident
-- evidence. Budgets include the no-fault state and permit repeated roots.
def strike (loss : J → E → Prop) (u : Option J) (e : E) :=
  ∃ j, u = some j ∧ loss j e
def outside (loss : J → E → Prop) (k : Nat) : Profile E (Fin k → Option J) :=
  ⟨fun _ => True, fun mask e => ¬∃ c, strike loss (mask c) e⟩

variable (loss : J → E → Prop)
def Each := ∀ j, b.Covers dep s (loss j)

theorem local_global (ok : b.OK) (t : b.Each dep s loss) (k : Nat) :
    (outside loss k).Shadow (b.reduced k dep) s := by
  intro mask _
  have one : ∀ c, b.Covers dep s (strike loss (mask c)) := by
    intro c
    cases mask c with
    | none =>
      obtain ⟨z,a,_⟩ := b.emptyCover dep s
      refine ⟨z,a,?_⟩
      rintro e l ⟨_,u,_⟩
      contradiction
    | some j =>
      obtain ⟨z,a,h⟩ := t j
      refine ⟨z,a,?_⟩
      rintro e l ⟨x,u,v⟩
      exact h e l ((Option.some.inj u).symm ▸ v)
  obtain ⟨f,m,p⟩ := b.combine dep s _ one
  exact ⟨f,⟨ok,m⟩,fun e u a d => a (p e u d)⟩

theorem recover (t : (outside loss 1).Shadow (b.reduced 1 dep) s) :
    b.Each dep s loss := by
  intro j
  obtain ⟨f,⟨_,m⟩,q⟩ := t (fun _ => some j) trivial
  refine ⟨fun i => f i 0,⟨fun i y => m.1 i y 0,fun i y => m.2.2 i y 0⟩,?_⟩
  intro e l y
  have hit : Hit dep f e := Classical.byContradiction fun z =>
    q e l z ⟨0,j,rfl,y⟩
  obtain ⟨i,c,h,p⟩ := hit
  rw [Subsingleton.elim c 0] at p
  exact ⟨i,h,p⟩

-- Universal preservation of nonempty Boolean exclusions at every
-- budget has a test requiring just one root at a time.
theorem allBudgets (ok : b.OK) :
    b.Each dep s loss ↔
      ∀ k, (outside loss k).Predicts (b.reduced k dep) s := by
  have c := fun k => Profile.tight (outside loss k) (b.reduced k dep) s
    ((b.legal k dep).mpr ok)
  exact ⟨fun d k => (c k).mp (b.local_global dep s loss ok d k),
    fun h => b.recover dep s loss ((c 1).mpr (h 1))⟩

theorem refutation (ok : b.OK) (fail : ¬b.Each dep s loss) :
    ∃ reports : E → Bool → Prop,
      ((b.reduced 1 dep).observe (fun _ => True) reports).Release s (· = false) ∧
      ((outside loss 1).observe (fun _ => True) reports).May s true := by
  apply Classical.byContradiction
  intro no
  apply fail
  apply b.recover dep s loss
  apply (Profile.tight (outside loss 1) (b.reduced 1 dep) s ((b.legal 1 dep).mpr ok)).mpr
  intro reports p w h
  cases w with
  | false => rfl
  | true => exact (no ⟨reports,p,h⟩).elim

-- In arbitrary scopes, every externally possible row survives.
theorem transport (ok : b.OK) (t : b.Each dep s loss)
    (k : Nat) (d : W → Prop) (a : E → W → Prop) (w : W)
    (h : ((outside loss k).observe d a).May s w) :
    b.Possible k dep d a s w :=
  (b.obstruction k dep d a s w).mp ((b.compile k dep d a s w).mpr
    (Profile.sufficient _ _ _ (b.local_global dep s loss ok t k) d a w h))

theorem release (ok : b.OK) (t : b.Each dep s loss)
    (k : Nat) (d : W → Prop) (a : E → W → Prop) (p : W → Prop)
    (life : ((outside loss k).observe d a).Live s)
    (q : ((b.allGraphs k dep).observe d a).Release s p) :
    ((outside loss k).observe d a).Release s p :=
  ⟨life,fun w h => q.2 w ((b.obstruction k dep d a s w).mpr
    (b.transport dep s loss ok t k d a w h))⟩
end File
end S6
