import Bindings637

/- The old event graph and the new system need not have the same faults.
   We preserve *possible worlds* under the fixed admissible-role semantics.
   This does not identify a real source, its probability, or the true partition. -/
namespace Joint637.Events
open S6
variable {I E J W N H : Type} (b : File I) (dep : E → I → Prop)
  (s : Pick E) (loss : J → E → Prop)

def touched (z : I → Prop) (e : E) := ∃ i, dep e i ∧ z i

/-- All claims affected by one possible class must be covered *together*. -/
def back := ∀ z, b.Cluster z → ∃ j : Option J, ∀ e, s e → touched dep z e →
    File.strike loss j e

def faithful := b.Each dep s loss ∧ back b dep s loss

def unitTest := ∀ r : E → Unit → Prop,
  b.Possible 1 dep (fun _ => True) r s () ↔
    ((File.outside loss 1).observe (fun _ => True) r).May s ()

/-- Reverse simulation from the roles model to an arbitrary event catalogue. -/
theorem liftMay (c : back b dep s loss)
    (k : Nat) (d : W → Prop) (r : E → W → Prop) (w : W)
    (h : b.Possible k dep d r s w) :
    ((File.outside loss k).observe d r).May s w := by
  obtain ⟨dw,_,f,paint,foe⟩ := h
  have one (i : Fin k) : ∃ j : Option J,
      ∀ e, s e → touched dep (fun n => f n i) e → File.strike loss j e :=
    c _ ⟨fun _ _ link => paint.1 _ _ i link, fun _ _ apart => paint.2.2 _ _ i apart⟩
  refine ⟨fun i => Classical.choose (one i),dw,trivial,?_⟩
  intro e m live
  apply Classical.byContradiction
  intro n
  obtain ⟨x,i,u,v⟩ := foe e m n
  exact live ⟨i,Classical.choose_spec (one i) e m ⟨x,u,v⟩⟩

theorem may (valid : b.OK) (c : faithful b dep s loss)
    (k : Nat) (d : W → Prop) (r : E → W → Prop) (w : W) :
    b.Possible k dep d r s w ↔ ((File.outside loss k).observe d r).May s w :=
  ⟨liftMay b dep s loss c.2 k d r w,b.transport dep s loss valid c.1 k d r w⟩

/-- One budget and a singleton world suffice for the converse, provided
    arbitrary evidence predicates are available. This is not one fixed test. -/
theorem fromUnit (eq : unitTest b dep s loss) : faithful b dep s loss := by
  constructor
  · intro j
    let r : E → Unit → Prop := fun e _ => ¬loss j e
    have event : ((File.outside loss 1).observe (fun _ => True) r).May s () := by
      exact ⟨fun _ => some j,trivial,trivial,fun e _ live d => live ⟨0,j,rfl,d⟩⟩
    obtain ⟨_,_,z,p,sub⟩ := (b.one dep (fun _ => True) r s ()).mp ((eq r).mpr event)
    exact ⟨z,p,fun e m u => sub e m (fun n => n u)⟩
  · intro z p
    let r : E → Unit → Prop := fun e _ => ¬ touched dep z e
    have source : b.Possible 1 dep (fun _ => True) r s () := by
      have valid : b.OK := by
        have sim := (eq (fun _ _ => True)).mpr ⟨fun _ => none,trivial,trivial,fun _ _ _ => trivial⟩
        exact sim.2.1
      refine (b.one dep _ _ s ()).mpr ⟨trivial,valid,z,p,?_⟩
      exact fun _ _ n => Classical.byContradiction n
    obtain ⟨mask,_,_,alive⟩ := (eq r).mp source
    refine ⟨mask 0,?_⟩
    intro e m t
    apply Classical.byContradiction
    intro n
    apply alive e m _ t
    rintro ⟨i,h⟩
    exact n ((Subsingleton.elim i (0 : Fin 1)) ▸ h)

theorem one_iff : unitTest b dep s loss ↔ b.OK ∧ faithful b dep s loss := by
  constructor
  · intro test
    have sim := (test (fun _ _ => True)).mpr ⟨fun _ => none,trivial,trivial,fun _ _ _ => trivial⟩
    exact ⟨sim.2.1,fromUnit b dep s loss test⟩
  · exact fun c r => may b dep s loss c.1 c.2 1 _ r ()

/-- A compressed catalogue may use just a covering set of clusters. -/
abbrev Cause := {z : I → Prop // b.Cluster z}
def event (u : Cause b) : E → Prop := touched dep u.val
def flat (u : J → E → Prop) : S7.Register E E J :=
  ⟨⟨id,fun _ _ => False,fun e j => u j e⟩,fun _ => True⟩

theorem flatLoss (j : J) (e : E) :
    (flat loss).t.lost j e ↔ loss j e := by
  constructor
  · rintro ⟨n,h,q⟩
    cases h with
    | start => exact q
    | up _ no => exact False.elim no
  · exact fun h => ⟨e,.start,h⟩

theorem generate : faithful b dep s (flat (event b dep)).t.lost := by
  constructor
  · exact fun j => ⟨j.val,j.property,fun e _ d => (flatLoss _ j e).mp d⟩
  · intro z p
    let j : Cause b := ⟨z,p⟩
    exact ⟨some j,fun e _ v => ⟨j,rfl,(flatLoss _ j e).mpr v⟩⟩

def exactEnds (a : S7.Register N E J) :=
  faithful b dep s a.t.lost ∧ faithful b dep s (a.t.fill a.c).lost

theorem generateEnds : exactEnds b dep s (flat (event b dep)) := by
  refine ⟨generate b dep s,?_⟩
  have fill : ((flat (event b dep)).t.fill (flat (event b dep)).c) =
      (flat (event b dep)).t := by
    simp [flat,Trail.fill]
  rw [fill]
  exact generate b dep s

theorem both (a : S7.Register N E J) (valid : b.OK)
    (m : exactEnds b dep s a) (k : Nat) (d : W → Prop) (r : E → W → Prop) (w : W) :
    let pos := b.Possible k dep d r s w
    (pos ↔ a.lo s k d r w) ∧ (pos ↔ a.hi s k d r w) :=
  ⟨may b dep s _ valid m.1 k d r w,may b dep s _ valid m.2 k d r w⟩

/-- No Cartesian product: decode each *whole* answer at the same world. -/
theorem answers (a : S7.Register N E J) (valid : b.OK) (m : exactEnds b dep s a)
    (k : Nat) (d : W → Prop) (r : E → W → Prop) (out : W → H → Prop) (y : H) :
    (∃ w, ((b.allGraphs k dep).observe d r).May s w ∧ out w y) ↔
      ∃ w, a.hi s k d r w ∧ out w y :=
  exists_congr fun w => and_congr_left fun _ =>
    (b.obstruction k dep d r s w).trans (both b dep s a valid m k d r w).2

theorem releases (a : S7.Register N E J) (valid : b.OK) (m : exactEnds b dep s a)
    (k : Nat) (d : W → Prop) (r : E → W → Prop) (p : W → Prop) :
    ((b.allGraphs k dep).observe d r).Release s p ↔ a.valid s k d r p := by
  rw [b.decideRelease,a.bounds]
  refine and_congr (exists_congr fun w => (both b dep s a valid m k d r w).1) ?_
  constructor
  · exact fun h w may' => Classical.byContradiction fun n => h w n
      (((both b dep s a valid m k d r w).2).mpr may')
  · exact fun h w n pos => n (h w (((both b dep s a valid m k d r w).2).mp pos))
end Joint637.Events
