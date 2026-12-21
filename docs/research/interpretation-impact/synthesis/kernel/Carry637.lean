import Front637
import Combined637

namespace Joint637.Events
open S6
variable {I E J W N H : Type} (b : File I) (dep : E → I → Prop)
  (all sub : Pick E) (loss : J → E → Prop)

theorem restrict (part : ∀ e, sub e → all e) (h : faithful b dep all loss) :
    faithful b dep sub loss := by
  constructor
  · intro j
    obtain ⟨z,p,v⟩ := h.1 j
    exact ⟨z,p,fun e u => v e (part e u)⟩
  · intro z p
    obtain ⟨j,v⟩ := h.2 z p
    exact ⟨j,fun e u => v e (part e u)⟩

theorem flatEnds (ok : faithful b dep all loss) : exactEnds b dep all (flat loss) := by
  have eq : (flat loss).t.lost = loss :=
    funext fun j => funext fun e => propext (flatLoss loss j e)
  have f : (flat loss).t.fill (flat loss).c = (flat loss).t := by simp [flat,Trail.fill]
  rw [exactEnds,f,eq]
  exact ⟨ok,ok⟩

/-- This witness is inexpensive to *state*. No claim of fast generation. -/
theorem compressed (xs : List E) (full : ∀ e, e ∈ xs) :
    exactEnds b dep all (flat (compact b dep all)) :=
  flatEnds _ _ _ _ (smallest b dep all xs full).1

variable (a : S7.Register N E J) (k : Nat) (d : W → Prop) (r : E → W → Prop)
  (bad : W → Prop)

def oldSupport :=
  (∀ e, sub e → all e) ∧ (∃ w, b.Possible k dep d r all w) ∧
    ∀ w, bad w → ¬ b.Possible k dep d r sub w

/-- A single comparison on the full intake suffices for *all* its subplans.
    The live witness must still come from that full intake. -/
theorem supports (valid : b.OK) (m : exactEnds b dep all a) :
    oldSupport b dep all sub k d r bad ↔ a.support bad k d r all sub := by
  have life : (∃ w, b.Possible k dep d r all w) ↔ ∃ w, a.lo all k d r w :=
    exists_congr fun w => (both b dep all a valid m k d r w).1
  unfold oldSupport S7.Register.support
  rw [life,S7.Register.readAt]
  apply and_congr_right
  intro u
  have test (w : W) : b.Possible k dep d r sub w ↔ a.hi sub k d r w :=
    may b dep sub _ valid (restrict b dep all sub _ u m.2) k d r w
  exact and_congr_right fun _ => forall_congr' fun w =>
    forall_congr' fun _ => not_congr (test w)

def best (qualify : Pick E → Prop) (menu : Pick E → Prop)
    (fee : Pick E → Nat) (s : Pick E) :=
  menu s ∧ qualify s ∧ ∀ t, menu t → qualify t → fee s ≤ fee t

/-- Equal feasible supports transport *all* ties under the same menu and
    price function. The price may charge for interactions between claims. -/
theorem allWinners (valid : b.OK) (m : exactEnds b dep all a)
    (menu : Pick E → Prop) (fee : Pick E → Nat) :
    best (fun t => oldSupport b dep all t k d r bad) menu fee =
      best (a.support bad k d r all) menu fee := by
  have eq : (fun t => oldSupport b dep all t k d r bad) = a.support bad k d r all :=
    funext fun t => propext (supports b dep all t a k d r bad valid m)
  rw [eq]

/-- End-to-end transfer for the technical claim. A new review can use a
    smaller catalogue of probes. This says nothing about an old sign-off. -/
theorem auditJoint {Q : Type} (valid : b.OK) (m : exactEnds b dep all a)
    (old : S7.System E) (allowed : Pick E → Prop) (row : Q → Pick E) (s : Pick Q)
    (passed : old.safe sub) (menu : allowed sub)
    (screen : (retry old (a.test bad k d r) allowed row).exactOn s) :
    oldSupport b dep all sub k d r bad ↔
      (∀ e, sub e → all e) ∧ (∃ v, a.lo all k d r v) ∧
      ∀ i, s i → S7.System.hit sub (row i) := by
  obtain ⟨h,c⟩ := ((retry old (a.test bad k d r) allowed row).transpose s).mp screen
  exact (supports b dep all sub a k d r bad valid m).trans
    (receipt old a bad k d r allowed row s all passed menu h c)

end Joint637.Events
